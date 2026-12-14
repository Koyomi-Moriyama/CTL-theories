From LTLTab Require Import nnf semantics seqt ptree proper traverse.
From Stdlib Require Import List Logic.ChoiceFacts.

Set Implicit Arguments.

(** EXPERIMENTAL LOGICAL DEPENDENCY.
    This is the only new axiom on experiment/au-dc. It is the functional
    dependent choice schema, with a Prop-valued sequence witness. It does not
    provide constructive indefinite description or a sigma-valued selector.
    The pre-choice baseline imports neither this module nor this axiom. *)
Axiom ctl_dependent_choice :
  forall A : Type, FunctionalDependentChoice_on A.

Definition au_dc_paths : subset_path_lifting :=
  dependent_choice_gives_subset_paths ctl_dependent_choice.

Theorem au_marked_child_unsatisfiable : forall c H phi psi n,
  gproper c -> beta_coverage c -> history_levels_ok H ->
  t_H c = (t_G c,S (List.length H)) :: H ->
  In (aunt phi psi) (t_G c) -> In (aunt phi psi,n) (t_uev c) ->
  List.length H < n -> unsatable (t_G c).
Proof. exact (@au_marked_child_unsatisfiable_assuming_paths au_dc_paths). Qed.

Theorem au_marked_parent_unsatisfiable : forall s c phi psi n,
  well_formed_seqt s -> In (t_dose c) (jump_child s) ->
  gproper c -> beta_coverage c -> In (aunt phi psi) (t_G c) ->
  In (aunt phi psi,n) (t_uev c) -> List.length (s_H s) < n ->
  unsatable (s_G s).
Proof. exact (@au_marked_parent_unsatisfiable_assuming_paths au_dc_paths). Qed.

Theorem covered_marked_closes : forall s xi (r : covered_marked_jump s xi),
  well_formed_seqt s -> unsatable (s_G s).
Proof. exact (@covered_marked_closes_assuming_paths au_dc_paths). Qed.

Definition covered_state_jump_rule_dc :=
  @covered_state_jump_rule_with_paths au_dc_paths.

Theorem au_dc_core_semantic_bound : au_core_semantic_bound.
Proof. exact (dependent_choice_gives_au_core_bound ctl_dependent_choice). Qed.
