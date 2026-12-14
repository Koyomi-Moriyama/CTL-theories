From LTLTab Require Import utils nnf fml closure semantics seqt ptree proper
  size unravel hintikka traverse au_choice rules.
From Stdlib Require Import List String Program.Wf Wellfounded.
Import ListNotations.
Set Implicit Arguments.

(** The recursion carries local certificates on well-formed sequents. Global
    filler and the original status are recovered only at the empty-history
    root. Every semantic closure uses the explicit DC dependency in au_choice. *)
Definition tableau_lt (child parent : wdoseqt) : Prop :=
  MR lexnat2 (fun s : wdoseqt => seqt_size (proj1_sig s)) child parent.

Lemma tableau_lt_wf : well_founded tableau_lt.
Proof. exact (lexnat2_wf (fun s : wdoseqt => seqt_size (proj1_sig s))). Qed.

Definition tableau_children (ss : wdoseqt)
  (recurse : forall child : wdoseqt, tableau_lt child ss ->
    covered_status (proj1_sig child)) (children : list doseqt) :
  Forall well_formed_seqt children ->
  Forall (fun c => MR lexnat2 seqt_size c (proj1_sig ss)) children ->
  covered_child_results children.
Proof.
  induction children as [|c cs IH]; intros HF HD.
  - exact covered_results_nil.
  - exact (@covered_results_cons c cs
      (recurse (exist _ c (Forall_inv HF)) (Forall_inv HD))
      (IH (Forall_inv_tail HF) (Forall_inv_tail HD))).
Defined.

Definition tableau_body (ss : wdoseqt)
  (recurse : forall child : wdoseqt, tableau_lt child ss ->
    covered_status (proj1_sig child)) : covered_status (proj1_sig ss) :=
  @execute_rule_dc (proj1_sig ss) (proj2_sig ss) (select_rule (proj1_sig ss))
    (@tableau_children ss recurse (request_children (select_rule (proj1_sig ss)))
      (request_children_well_formed _ (proj2_sig ss))
      (request_children_decrease _ (wf_regular (proj2_sig ss)))).

Definition tableau : forall ss : wdoseqt, covered_status (proj1_sig ss) :=
  Fix tableau_lt_wf (fun ss => covered_status (proj1_sig ss)) tableau_body.

Lemma tableau_children_ext : forall ss f g,
  (forall c H, f c H = g c H) -> forall cs HF HD,
  @tableau_children ss f cs HF HD = @tableau_children ss g cs HF HD.
Proof.
  intros ss f g Heq cs. induction cs as [|c cs IH]; intros HF HD; simpl.
  - reflexivity.
  - rewrite Heq, IH. reflexivity.
Qed.

Lemma tableau_body_ext : forall (ss : wdoseqt)
  (f g : forall child : wdoseqt, tableau_lt child ss -> covered_status (proj1_sig child)),
  (forall c H, f c H = g c H) -> tableau_body f = tableau_body g.
Proof.
  intros ss f g Heq. unfold tableau_body.
  rewrite (@tableau_children_ext ss f g Heq). reflexivity.
Qed.

Theorem tableau_equation : forall ss,
  tableau ss = tableau_body (fun child _ => tableau child).
Proof.
  intro ss. exact (@Init.Wf.Fix_eq wdoseqt tableau_lt tableau_lt_wf
    (fun s => covered_status (proj1_sig s)) tableau_body tableau_body_ext ss).
Qed.

Definition mk_root := initial_sequent.
Definition mk_root_sseqt (G : list nnf) : wdoseqt :=
  exist _ (mk_root G) (initial_sequent_well_formed G).

Theorem mk_root_pseqt : forall G, regular (mk_root G).
Proof. intro G. exact (wf_regular (initial_sequent_well_formed G)). Qed.

Definition tableau_initial (G : list nnf) : status (mk_root G) :=
  initial_status_upgrade (tableau (mk_root_sseqt G)).

Definition tableau_open (G : list nnf) : bool :=
  match tableau (mk_root_sseqt G) with
  | covered_open _ => true
  | covered_closed _ => false
  end.

Theorem ltree_from_G : forall G,
  tableau_open G = true ->
  {Tl : ltree | gproper (l_root Tl) /\ G = t_G (l_root Tl)}.
Proof.
  intros G H. unfold tableau_open in H.
  destruct (tableau (mk_root_sseqt G)) as [r|Hu]; [|discriminate].
  destruct (initial_open_tree r) as [Tl [Hp Hd]].
  exists Tl. split; [exact Hp|].
  unfold t_G. rewrite Hd. reflexivity.
Defined.

Theorem tableau_closed_unsatisfiable : forall G,
  tableau_open G = false -> unsatable G.
Proof.
  intros G H. unfold tableau_open in H.
  destruct (tableau (mk_root_sseqt G)) as [r|Hu]; [discriminate|exact Hu].
Qed.

Theorem completeness : forall G, satable G -> tableau_open G = true.
Proof.
  intros G [M [w [HM HG]]]. destruct (tableau_open G) eqn:H; [reflexivity|].
  exfalso. exact (@tableau_closed_unsatisfiable G H M w HM HG).
Qed.

Theorem soundness : forall G, tableau_open G = true -> satable G.
Proof.
  intros G H. destruct (@ltree_from_G G H) as [Tl [Hp HG]].
  rewrite HG. exact (model_existence Tl Hp).
Qed.

Theorem correctness : forall G, tableau_open G = true <-> satable G.
Proof. intro G. split; [apply soundness|apply completeness]. Qed.

Theorem tableau_open_of_unsatisfiable : forall G,
  unsatable G -> tableau_open G = false.
Proof.
  intros G Hu. destruct (tableau_open G) eqn:H; [|reflexivity].
  destruct (@soundness G H) as [M [w [HM HG]]]. exfalso. exact (@Hu M w HM HG).
Qed.

Theorem closed_correctness : forall G,
  tableau_open G = false <-> unsatable G.
Proof.
  intro G. split; [apply tableau_closed_unsatisfiable|apply tableau_open_of_unsatisfiable].
Qed.

Definition decide_satisfiable G : {satable G} + {unsatable G}.
Proof.
  destruct (tableau_open G) eqn:H.
  - left. exact (@soundness G H).
  - right. exact (@tableau_closed_unsatisfiable G H).
Defined.

Definition fml_tableau_open (G : list fml) : bool := tableau_open (map to_nnf G).

(** The legacy fml_satable admits dead ends and is not the semantics decided
    by this CTL tableau. Use the existing complete-frame interface, preserving
    both original force definitions and the already verified model_existence. *)
Theorem fml_correctness : forall G,
  fml_tableau_open G = true <-> complete_fml_satable G.
Proof.
  intro G. unfold fml_tableau_open. rewrite correctness.
  symmetry. apply complete_fml_satable_nnf_iff.
Qed.

(** End-to-end regressions: unlike a local certificate test, these invoke
    the driver at an empty-history root. *)
Theorem tableau_empty_open : tableau_open [] = true.
Proof. apply completeness. exact initial_empty_model. Qed.

Theorem tableau_eu_coverage_regression :
  tableau_open (s_G postponed_parent) = true.
Proof. apply completeness. exact postponed_parent_satisfiable. Qed.

Theorem tableau_eu_reset_regression :
  tableau_open (s_G covered_loop_parent) = true.
Proof. apply completeness. exact covered_loop_parent_satisfiable. Qed.

Theorem tableau_au_marked_regression :
  tableau_open (s_G choice_parent) = false.
Proof.
  apply tableau_open_of_unsatisfiable.
  exact (@covered_marked_closes choice_parent (enext choice_not_atom)
    choice_parent_marked choice_parent_wf).
Qed.

Theorem tableau_au_loop_regression : tableau_open choice_gamma = false.
Proof.
  apply tableau_open_of_unsatisfiable. intros M w HM HG.
  exact (@covered_marked_closes choice_parent (enext choice_not_atom)
    choice_parent_marked choice_parent_wf M w HM (choice_gamma_satisfies_parent HM HG)).
Qed.
