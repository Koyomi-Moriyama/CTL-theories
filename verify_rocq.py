#!/usr/bin/env python3
"""Compile fresh source copies, audit assumptions, then run the Rocq kernel checker."""
import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess
import tempfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--with-driver", action="store_true")
    parser.add_argument("--rocq", default=shutil.which("rocq") or str(
        Path.home() / ".opam/rocq-9.1/bin/rocq"))
    args = parser.parse_args()
    source = Path(__file__).resolve().parent
    output = Path(tempfile.mkdtemp(prefix="ctl-rocq-verify-"))
    clean = output / "sources"
    clean.mkdir()
    print(f"Verification directory: {output}", flush=True)
    modules = "utils nnf closure seqt semantics fml ptree proper size unravel hintikka traverse au_choice rules prune".split()
    if args.with_driver:
        modules.append("tableau")
    hashes = []
    for module in modules:
        filename = module + ".v"
        shutil.copy2(source / filename, clean / filename)
        hashes.append(hashlib.sha256((clean / filename).read_bytes()).hexdigest() + "  " + filename)
    (output / "source-sha256.txt").write_text("\n".join(hashes) + "\n")

    def run(label, arguments):
        result = subprocess.run([args.rocq, *arguments], cwd=clean,
                                capture_output=True, text=True)
        (output / (label + ".log")).write_text(result.stdout + result.stderr)
        print(f"{label}: {result.returncode}", flush=True)
        if result.returncode:
            print(result.stdout + result.stderr, flush=True)
            raise SystemExit(result.returncode)
        return result.stdout

    print(run("version", ["--version"]), flush=True)
    compile_args = ["compile", "-w", "-deprecated-missing-stdlib", "-R", ".", "LTLTab"]
    for module in modules:
        run(module, [*compile_args, module + ".v"])

    names = [
        "au_fulfilment", "eu_fulfilment", "model_existence",
        "au_bad_traverse_to_state", "au_bad_step",
        "ctl_dependent_choice", "au_dc_paths", "au_marked_child_unsatisfiable",
        "au_marked_parent_unsatisfiable", "covered_marked_closes",
        "execute_rule_dc", "execute_initial_rule_dc",
        "postponed_tree_rejected_by_coverage", "covered_loop_state_rule_returns_open",
        "request_children_decrease", "initial_empty_global_tree",
    ]
    imports = "nnf semantics proper unravel hintikka traverse au_choice rules prune"
    if args.with_driver:
        imports += " tableau"
        names += ["tableau", "tableau_open", "completeness", "soundness", "correctness",
                  "fml_correctness", "ltree_from_G", "tableau_equation",
                  "closed_correctness", "decide_satisfiable", "tableau_initial",
                  "tableau_eu_coverage_regression", "tableau_eu_reset_regression",
                  "tableau_au_marked_regression", "tableau_au_loop_regression"]
    audit = f"From LTLTab Require Import {imports}.\n"
    audit += "\n".join(f"Check {name}.\nPrint Assumptions {name}." for name in names)
    (clean / "Verification.v").write_text(audit + "\n")
    print(run("assumptions", [*compile_args, "Verification.v"]), flush=True)
    run("kernel-check", ["check", "-silent", "-R", ".", "LTLTab",
                         "LTLTab.Verification", "LTLTab.fml"])
    if args.with_driver:
        (clean / "Extract.v").write_text(
            'From LTLTab Require Import tableau traverse seqt.\n'
            'From Stdlib Require Import Extraction.\n'
            'Extraction Language OCaml.\n'
            'Extraction "Tableau.ml" tableau_open choice_gamma choice_parent '
            'covered_loop_parent postponed_parent.\n')
        run("extraction", [*compile_args, "Extract.v"])
        extracted = (clean / "Tableau.ml").read_text()
        if "AXIOM TO BE REALIZED" in extracted:
            raise SystemExit("Unexpected computational axiom in extracted driver")
        (clean / "Smoke.ml").write_text('''open Tableau
let rec seq = function [] -> Nil | x::xs -> Cons(x,seq xs)
let p = Var EmptyString
let np = Neg EmptyString
let ff = And(p,np)
let run name g expected =
  let got = match tableau_open g with True -> true | False -> false in
  Printf.printf "%s: %b (expected %b)\\n%!" name got expected;
  if got <> expected then exit 1
let () =
 run "empty / serial / blocked" Nil true;
 run "literal" (seq [p]) true;
 run "contradiction" (seq [p;np]) false;
 run "alpha contradiction" (seq [And(p,np)]) false;
 run "beta alternate" (seq [Or(p,np)]) true;
 run "multiple EX branches" (seq [Enext p; Enext np]) true;
 run "AX EX conflict" (seq [Anext p; Enext np]) false;
 run "serial AX false" (seq [Anext ff]) false;
 run "EU immediate" (seq [Eunt(p,p)]) true;
 run "AU immediate" (seq [Aunt(p,p)]) true;
 run "EU impossible" (seq [Eunt(p,ff)]) false;
 run "AU impossible" (seq [Aunt(p,ff)]) false;
 run "EX EU coverage regression" postponed_parent.s_G true;
 run "EU principal key regression" covered_loop_parent.s_G true;
 run "AU choice loop" choice_gamma false;
 run "AU marked parent" choice_parent.s_G false
''')
        ocamlc = Path(args.rocq).resolve().with_name("ocamlc")
        if not ocamlc.is_file():
            ocamlc = shutil.which("ocamlc")
        if not ocamlc:
            raise SystemExit("ocamlc is required for extracted driver smoke tests")
        commands = [[str(ocamlc), "-c", "Tableau.mli"],
                    [str(ocamlc), "-c", "Tableau.ml"],
                    [str(ocamlc), "-o", "smoke", "Tableau.cmo", "Smoke.ml"],
                    [str(clean / "smoke")]]
        for index, command in enumerate(commands):
            result = subprocess.run(command, cwd=clean, capture_output=True,
                                    text=True, timeout=60)
            (output / f"smoke-{index}.log").write_text(result.stdout + result.stderr)
            print(result.stdout + result.stderr, end="", flush=True)
            if result.returncode:
                raise SystemExit(result.returncode)
    (output / "SUCCESS").write_text("Fresh compilation and kernel checking passed.\n")
    print(f"VERIFIED: {len(modules)} source modules; logs at {output}", flush=True)


if __name__ == "__main__":
    main()
