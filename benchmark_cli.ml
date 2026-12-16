(* Text frontend only. All NNF conversion and satisfiability decisions are
   performed by the unmodified Rocq-extracted Tableau module. *)
open Tableau

exception Parse_error of int * Stdlib.String.t
type token = { text : Stdlib.String.t; offset : int }

let coq_bool b = if b then True else False
let coq_ascii c =
  let n = Char.code c in
  let bit k = coq_bool (n land (1 lsl k) <> 0) in
  Ascii (bit 0, bit 1, bit 2, bit 3, bit 4, bit 5, bit 6, bit 7)
let coq_string s =
  let result = ref EmptyString in
  for i = Stdlib.String.length s - 1 downto 0 do
    result := String (coq_ascii s.[i], !result)
  done;
  !result

let truth = Orf (Varf EmptyString, Negf (Varf EmptyString))
let falsity = Andf (Varf EmptyString, Negf (Varf EmptyString))

let lex input =
  let size = Stdlib.String.length input in
  let word = function
    | 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' -> true
    | _ -> false in
  let rec scan i acc =
    if i = size then Array.of_list (List.rev ({text="<eof>";offset=i}::acc))
    else match input.[i] with
    | ' ' | '\t' | '\r' | '\n' -> scan (i+1) acc
    | '(' | ')' | '~' | '&' | '|' ->
        scan (i+1) ({text=Stdlib.String.make 1 input.[i];offset=i}::acc)
    | '=' when i+1 < size && input.[i+1] = '>' ->
        scan (i+2) ({text="=>";offset=i}::acc)
    | c when word c ->
        let j = ref (i+1) in
        while !j < size && word input.[!j] do incr j done;
        scan !j ({text=Stdlib.String.sub input i (!j-i);offset=i}::acc)
    | c -> raise (Parse_error (i, Printf.sprintf "unexpected character %C" c))
  in scan 0 []

let parse input =
  let tokens = lex input in
  let cursor = ref 0 in
  let peek () = tokens.(!cursor).text in
  let take () = let t = tokens.(!cursor) in incr cursor; t.text in
  let error message = raise (Parse_error (tokens.(!cursor).offset, message)) in
  let expect s = if peek () = s then ignore (take ()) else error ("expected " ^ s) in
  let rec implication () =
    let left = disjunction () in
    if peek () = "=>" then (ignore (take ()); Implf (left, implication ())) else left
  and disjunction () =
    let left = ref (conjunction ()) in
    while peek () = "|" do ignore (take ()); left := Orf (!left, conjunction ()) done;
    !left
  and conjunction () =
    let left = ref (unary ()) in
    while peek () = "&" do ignore (take ()); left := Andf (!left, unary ()) done;
    !left
  and unary () =
    match peek () with
    | "~" -> ignore (take ()); Negf (unary ())
    | "(" -> ignore (take ()); let f = implication () in expect ")"; f
    | "AX" -> ignore (take ()); Anextf (unary ())
    | "EX" -> ignore (take ()); Enextf (unary ())
    | "AF" -> ignore (take ()); Auntf (truth, unary ())
    | "EF" -> ignore (take ()); Euntf (truth, unary ())
    | "AG" -> ignore (take ()); Negf (Euntf (truth, Negf (unary ())))
    | "EG" -> ignore (take ()); Negf (Auntf (truth, Negf (unary ())))
    | "A" | "E" ->
        let quantifier = take () in
        expect "(";
        let left = implication () in
        let operator = peek () in
        if operator <> "U" && operator <> "B" then error "expected U or B";
        ignore (take ());
        let right = implication () in expect ")";
        (match quantifier, operator with
         | "A", "U" -> Auntf (left,right)
         | "E", "U" -> Euntf (left,right)
         | "A", "B" -> Abeff (left,right)
         | "E", "B" -> Ebeff (left,right)
         | _ -> assert false)
    | "True" -> ignore (take ()); truth
    | "False" -> ignore (take ()); falsity
    | "<eof>" | ")" | "&" | "|" | "=>" | "U" | "B" -> error "expected formula"
    | atom -> ignore (take ()); Varf (coq_string atom)
  in
  let result = implication () in
  if peek () <> "<eof>" then error "trailing input";
  result

let native_string s =
  let buffer = Buffer.create 16 in
  let bit = function True -> 1 | False -> 0 in
  let rec loop = function
    | EmptyString -> Buffer.contents buffer
    | String (Ascii (a,b,c,d,e,f,g,h), tail) ->
        Buffer.add_char buffer (Char.chr (bit a + 2*bit b + 4*bit c + 8*bit d +
          16*bit e + 32*bit f + 64*bit g + 128*bit h));
        loop tail
  in loop s

let print_nnf formula =
  let rec emit = function
    | Var p -> Printf.printf "(var %S)" (native_string p)
    | Neg p -> Printf.printf "(neg %S)" (native_string p)
    | And (a,b) -> binary "and" a b
    | Or (a,b) -> binary "or" a b
    | Ebef (a,b) -> binary "ebef" a b
    | Abef (a,b) -> binary "abef" a b
    | Eunt (a,b) -> binary "eunt" a b
    | Aunt (a,b) -> binary "aunt" a b
    | Enext a -> unary "enext" a
    | Anext a -> unary "anext" a
  and unary op a = Printf.printf "(%s " op; emit a; print_char ')'
  and binary op a b = Printf.printf "(%s " op; emit a; print_char ' '; emit b; print_char ')'
  in emit formula; print_newline ()

let () =
  try
    let input = Buffer.create 4096 in
    (try while true do Buffer.add_string input (read_line ()); Buffer.add_char input '\n' done
     with End_of_file -> ());
    let formula = parse (Buffer.contents input) in
    if Array.length Sys.argv = 2 && Sys.argv.(1) = "--parse-only" then print_endline "PARSED"
    else if Array.length Sys.argv = 2 && Sys.argv.(1) = "--nnf" then print_nnf (to_nnf formula)
    else if Array.length Sys.argv <> 1 then (prerr_endline "usage: ctl-benchmark [--parse-only|--nnf] < formula"; exit 2)
    else match fml_tableau_open (Cons (formula,Nil)) with
      | True -> print_endline "SAT"
      | False -> print_endline "UNSAT"
  with
  | Parse_error (position,message) -> Printf.eprintf "PARSE_ERROR at byte %d: %s\n" position message; exit 2
  | Stack_overflow -> prerr_endline "STACK_OVERFLOW"; exit 3
  | Out_of_memory -> prerr_endline "OUT_OF_MEMORY"; exit 4
