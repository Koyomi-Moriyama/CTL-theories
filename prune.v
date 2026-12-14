Require Import ptree.
Require Import List Arith.Wf_nat.
Import ListNotations.

Set Implicit Arguments.

Inductive open_reachable (root : ptree) : ptree -> Prop :=
| open_reachable_root :
    t_mrk root = false ->
    open_reachable root root

| open_reachable_step :
    forall parent child,
      open_reachable root parent ->
      is_child child parent ->
      t_mrk child = false ->
      open_reachable root child.

Definition valid_jump_node (root j : ptree) : Prop :=
  open_reachable root j /\ t_isjump j.

Lemma open_reachable_unmarked :
  forall root x,
    open_reachable root x ->
    t_mrk x = false.
Proof.
  intros root x H.
  induction H; assumption.
Qed.

Lemma open_reachable_desceq :
  forall root x,
    open_reachable root x ->
    x <=/ root.
Proof.
  intros root x H.
  induction H.
  - apply desceq_refl.
  - eapply child_desceq; eauto.
Qed.

Lemma valid_jump_node_isjump :
  forall root j,
    valid_jump_node root j ->
    t_isjump j.
Proof.
  intros root j [_ Hj].
  exact Hj.
Qed.

Lemma valid_jump_node_unmarked :
  forall root j,
    valid_jump_node root j ->
    t_mrk j = false.
Proof.
  intros root j [Hreach _].
  now apply open_reachable_unmarked in Hreach.
Qed.


(** Child lists include both alternatives and every temporal successor. *)
Definition node_children (x : ptree) : list ptree :=
  match x with
  | talpha c _ _ | tbeta1 c _ _ _ | tbeta2 c _ _ _ => [c]
  | talt c1 c2 _ _ _ => [c1;c2]
  | tjump cs _ _ => cs
  end.

Lemma node_children_spec : forall x c, In c (node_children x) <-> is_child c x.
Proof. intros x c. destruct x; simpl; intuition congruence. Qed.

Fixpoint collect_open_nodes (x : ptree) : list ptree :=
  if t_mrk x then [] else x ::
  match x with
  | talpha c _ _ | tbeta1 c _ _ _ | tbeta2 c _ _ _ => collect_open_nodes c
  | talt c1 c2 _ _ _ => collect_open_nodes c1 ++ collect_open_nodes c2
  | tjump cs _ _ => flat_map collect_open_nodes cs
  end.

Lemma collect_open_nodes_equation : forall x,
  collect_open_nodes x =
  if t_mrk x then [] else x :: flat_map collect_open_nodes (node_children x).
Proof.
  intro x. destruct x; cbn [collect_open_nodes node_children];
    destruct (t_mrk _); try reflexivity; cbn [flat_map]; now rewrite ?app_nil_r.
Qed.

Lemma open_reachable_lift_child : forall root c j,
  t_mrk root = false -> is_child c root ->
  open_reachable c j -> open_reachable root j.
Proof.
  intros root c j Hroot Hc H. induction H.
  - eapply open_reachable_step; [constructor; exact Hroot|exact Hc|exact H].
  - eapply open_reachable_step; eauto.
Qed.

Lemma open_reachable_unfold : forall root j,
  open_reachable root j <->
  t_mrk root = false /\
    (j = root \/ exists c, is_child c root /\ open_reachable c j).
Proof.
  intros root j. split.
  - intro H. induction H as [Hroot|p c Hreach IH Hc Hmark].
    + split; [exact Hroot|now left].
    + destruct IH as [Hroot [->|[d [Hd Hreachd]]]].
      * split; [exact Hroot|]. right. exists c. split; [exact Hc|now constructor].
      * split; [exact Hroot|]. right. exists d. split; [exact Hd|].
        eapply open_reachable_step; eauto.
  - intros [Hroot [->|[c [Hc Hreach]]]]; [now constructor|].
    eapply open_reachable_lift_child; eauto.
Qed.

Lemma collect_open_nodes_spec : forall root j,
  In j (collect_open_nodes root) <-> open_reachable root j.
Proof.
  intro root. induction root as [root IH] using
    (well_founded_induction (well_founded_ltof ptree tree_size)). intro j.
  rewrite collect_open_nodes_equation, open_reachable_unfold.
  destruct (t_mrk root) eqn:Hmark; [simpl; intuition discriminate|].
  simpl. split.
  - intros [E|H]; split; [reflexivity|left; congruence|reflexivity|].
    right. apply in_flat_map in H. destruct H as [c [Hc Hj]].
    apply node_children_spec in Hc. exists c. split; [exact Hc|].
    apply (IH c (child_lt_tree_size Hc)). exact Hj.
  - intros [_ [E|[c [Hc Hj]]]]; [left; congruence|]. right.
    apply in_flat_map. exists c. split; [now apply node_children_spec|].
    apply (IH c (child_lt_tree_size Hc)). exact Hj.
Qed.

Definition valid_jump_nodes (x : ptree) : list ptree :=
  filter (fun j => if t_isstate_dec j then true else false) (collect_open_nodes x).

Theorem valid_jump_nodes_spec : forall root j,
  In j (valid_jump_nodes root) <-> valid_jump_node root j.
Proof.
  intros root j. unfold valid_jump_nodes, valid_jump_node.
  rewrite filter_In, collect_open_nodes_spec.
  destruct (t_isstate_dec j) as [Hj|Hj]; simpl; intuition discriminate.
Qed.
