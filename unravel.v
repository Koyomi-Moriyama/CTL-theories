Require Import utils.
Require Import nnf.
Require Import closure.
Require Import semantics.
Require Import seqt.
Require Import ptree.
Require Import proper.

Require Import Arith.
Require Import Nat.
Require Import List.
Require Import ListSet.
Require Import SetoidList.
Import ListNotations.
Require Import Relations.
Require Import Wellfounded.
Require Import Lia.

Require Import Classical.

Set Implicit Arguments.

Section Unravelling.

Variable Tl : ltree.
Hypothesis gpt : gproper (l_root Tl).

(** Unravelling configurations. The root is fixed; gpt is the global properness hypothesis. *)

Record uconfig : Type :=
{
  u_trail : list ptree;
  u_node  : ptree;
  u_in_root : u_node <=/ l_root Tl
}.

Definition alternate_choice
  (p : list ptree)
  (x c1 c2 : ptree) :=
  if even (count_occ ptree_eqdec p x)
  then c1
  else c2.

Lemma alternate_choice_or :
  forall p x c1 c2,
    alternate_choice p x c1 c2 = c1 \/
    alternate_choice p x c1 c2 = c2.
Proof.
  intros p x c1 c2.
  unfold alternate_choice.
  destruct (even (count_occ ptree_eqdec p x));
    [now left | now right].
Qed.

(** Blocking and virtual successors. A virtual target is an ancestor of its source. *)

Definition blocked_target
  (x : ptree)
  (c : doseqt)
  (Hx : x <=/ l_root Tl)
  (Hb : blocked_candidate x c)
  : { y : ptree |
      loop_target x c y (l_root Tl) } :=
  l_looper Tl Hx Hb.

Record unode : Type :=
{
  u_curr : uconfig
}.

Lemma blocked_candidate_dec :
  forall x c,
    {blocked_candidate x c} +
    {~ blocked_candidate x c}.
Proof.
  intros x c.
  destruct x as [x fs xi|x bt fs xi|x bt fs xi|x1 x2 bt fs xi|cs fs xi].
  - right. intro H. destruct H as [H _]. simpl in H. contradiction.
  - right. intro H. destruct H as [H _]. simpl in H. contradiction.
  - right. intro H. destruct H as [H _]. simpl in H. contradiction.
  - right. intro H. destruct H as [H _]. simpl in H. contradiction.
  - destruct (in_dec seqt_eqdec c (temporary_jump_child (t_dose (tjump cs fs xi))))
    as [Hc|Hc].
    + destruct (get_blocker_G (s_G c) (t_dose (tjump cs fs xi))) as [Hb|Hnb].
      { left. split; [simpl; reflexivity|]. split; [exact Hc|].
        exists (proj1_sig Hb). exact (proj2_sig Hb). }
      { right. intro Hblocked. apply Hnb.
        destruct Hblocked as [_ [_ [h [Hhin Heq]]]].
        apply InA_alt. exists (fst h).
        split.
        - apply eqset_sym. exact Heq.
        - apply in_map. exact Hhin. }
    + right. intro Hblocked. apply Hc. exact (proj1 (proj2 Hblocked)).
Defined.

Definition virtual_target_of
  (x : ptree)
  (c : doseqt)
  (Hx : x <=/ l_root Tl)
  (Hb : blocked_candidate x c) : ptree :=
  proj1_sig (blocked_target Hx Hb).

Lemma virtual_target_of_spec :
  forall (x : ptree)
         (c : doseqt)
         (Hx : x <=/ l_root Tl)
         (Hb : blocked_candidate x c),
    loop_target
      x c
      (virtual_target_of (x := x) (c := c) Hx Hb)
      (l_root Tl).
Proof.
  intros x c Hx Hb.
  unfold virtual_target_of.
  destruct (blocked_target (x := x) (c := c) Hx Hb)
    as [y Hy].
  simpl.
  exact Hy.
Qed.

Definition virtual_target_opt
  (x : ptree)
  (Hx : x <=/ l_root Tl)
  (c : doseqt) : option ptree :=
  match blocked_candidate_dec x c with
  | left Hb =>
      Some (virtual_target_of (x := x) (c := c) Hx Hb)
  | right _ => None
  end.

Lemma virtual_target_opt_sound :
  forall (x : ptree) (Hx : x <=/ l_root Tl) (c : doseqt) (y : ptree),
    virtual_target_opt (x := x) Hx c = Some y ->
    blocked_candidate x c /\
    loop_target x c y (l_root Tl).
Proof.
  intros x Hx c y Hopt.
  unfold virtual_target_opt in Hopt.
  destruct (blocked_candidate_dec x c) as [Hb|Hnb].
  - split; [exact Hb|].
    injection Hopt. intro Heq. rewrite <- Heq.
    apply virtual_target_of_spec.
  - discriminate.
Qed.

Fixpoint virtual_targets_aux
  (x : ptree)
  (Hx : x <=/ l_root Tl)
  (cs : list doseqt)
  : list ptree :=
  match cs with
  | [] => []
  | c :: cs' =>
      match blocked_candidate_dec x c with
      | left Hb =>
          virtual_target_of
            (x := x) (c := c) Hx Hb
          ::
          virtual_targets_aux
            (x := x) Hx cs'
      | right _ =>
          virtual_targets_aux
            (x := x) Hx cs'
      end
  end.

Definition virtual_targets
  (x : ptree)
  (Hx : x <=/ l_root Tl)
  : list ptree :=
  virtual_targets_aux
    (x := x)
    Hx
    (temporary_jump_child (t_dose x)).

Definition virtual_step
  (x : ptree)
  (Hx : x <=/ l_root Tl)
  (y : ptree) : Prop :=
  exists c,
    In c (temporary_jump_child (t_dose x)) /\
    virtual_target_opt (x := x) Hx c = Some y.

Lemma virtual_target_opt_blocked :
  forall (x : ptree) (Hx : x <=/ l_root Tl) (c : doseqt)
    (Hb : blocked_candidate x c),
    virtual_target_opt (x := x) Hx c =
    Some (virtual_target_of (x := x) (c := c) Hx Hb).
Proof.
  intros x Hx c Hb. unfold virtual_target_opt.
  destruct (blocked_candidate_dec x c) as [Hb'|Hnb].
  - assert (E : Hb' = Hb) by apply proof_irrelevance.
    rewrite E. reflexivity.
  - contradiction.
Qed.

Lemma virtual_target_opt_unblocked :
  forall (x : ptree) (Hx : x <=/ l_root Tl) (c : doseqt),
    ~ blocked_candidate x c ->
    virtual_target_opt (x := x) Hx c = None.
Proof.
  intros x Hx c Hnb. unfold virtual_target_opt.
  destruct (blocked_candidate_dec x c) as [Hb|Hnb']; [contradiction|reflexivity].
Qed.

Lemma virtual_targets_aux_spec :
  forall (x : ptree) (Hx : x <=/ l_root Tl) (cs : list doseqt) (y : ptree),
    In y (virtual_targets_aux (x := x) Hx cs) <->
    exists c, In c cs /\
      virtual_target_opt (x := x) Hx c = Some y.
Proof.
  intros x Hx cs. induction cs as [|c cs IH]; intros y.
  - simpl. split.
    + intro H. contradiction.
    + intro H. destruct H as [c [H _]]. contradiction.
  - simpl. destruct (blocked_candidate_dec x c) as [Hb|Hnb].
    + simpl. rewrite IH. split.
      * intros [Heq|Hin].
        -- exists c. split; [left; reflexivity|].
           subst y. apply virtual_target_opt_blocked.
        -- destruct Hin as [c' [Hinc' Hopt]].
           exists c'. split; [right; exact Hinc'|exact Hopt].
      * intros [c' [Hinc Hopt]]. destruct Hinc as [Heq|Hinc].
        -- subst c'. left. rewrite (virtual_target_opt_blocked (x := x) (c := c) Hx Hb) in Hopt.
           injection Hopt. intro E. exact E.
        -- right. exists c'. split; assumption.
    + simpl. rewrite IH. split.
      * intros [c' [Hinc Hopt]]. exists c'. split; [right; exact Hinc|exact Hopt].
      * intros [c' [Hinc Hopt]]. destruct Hinc as [Heq|Hinc].
        -- subst c'. rewrite (virtual_target_opt_unblocked (x := x) (c := c) Hx Hnb) in Hopt. discriminate.
        -- exists c'. split; assumption.
Qed.

Lemma virtual_targets_spec :
  forall (x : ptree) (Hx : x <=/ l_root Tl) (y : ptree),
    In y (virtual_targets (x := x) Hx) <->
    virtual_step (x := x) Hx y.
Proof.
  intros x Hx y. unfold virtual_targets, virtual_step.
  apply virtual_targets_aux_spec.
Qed.

(** Successor relation, including trail update and deterministic beta alternation. *)

Record psgu (prev curr : uconfig) : Prop :=
{
  sgu_trail_eq :
    u_trail curr = u_trail prev ++ [u_node prev];

  sgu_nonjump :
    ~ t_isjump (u_node prev) ->
    is_child (u_node curr) (u_node prev);

  sgu_jump :
    t_isjump (u_node prev) ->
    is_child (u_node curr) (u_node prev) \/
    virtual_step (x := u_node prev) (u_in_root prev) (u_node curr);

  sgu_alt_choice :
    forall c1 c2 bt fs phi,
      u_node prev = talt c1 c2 bt fs phi ->
      u_node curr =
        alternate_choice
          (u_trail prev)
          (u_node prev)
          c1 c2
}.

Definition jump_next_nodes
  (x : ptree)
  (Hx : x <=/ l_root Tl)
  : list ptree :=
  match x with
  | tjump cs fs xi =>
      nodup ptree_eqdec
        (cs ++ virtual_targets (x := x) Hx)
  | _ =>
      []
  end.

Lemma jump_next_nodes_spec :
  forall (x : ptree) (Hx : x <=/ l_root Tl) (y : ptree),
    t_isjump x ->
    In y (jump_next_nodes (x := x) Hx) <->
      is_child y x \/ virtual_step (x := x) Hx y.
Proof.
  intros x Hx y Hjump.
  destruct x as [c fs xi|c bt fs xi|c bt fs xi|c1 c2 bt fs xi|cs fs xi];
    simpl in Hjump; try contradiction.
  simpl.
  rewrite nodup_In.
  rewrite in_app_iff.
  rewrite virtual_targets_spec.
  tauto.
Qed.

Corollary jump_next_nodes_sound :
  forall (x : ptree) (Hx : x <=/ l_root Tl) (y : ptree),
    t_isjump x ->
    In y (jump_next_nodes (x := x) Hx) ->
    is_child y x \/
    exists c,
      blocked_candidate x c /\
      loop_target x c y (l_root Tl).
Proof.
  intros x Hx y Hjump Hin.
  apply (proj1 (jump_next_nodes_spec (x := x) Hx y Hjump)) in Hin.
  destruct Hin as [Hchild|Hvirtual].
  - left. exact Hchild.
  - right. destruct Hvirtual as [c [Hc Hopt]].
    exists c. exact (virtual_target_opt_sound (x := x) Hx c Hopt).
Qed.

(** Finite successor generation. *)

Definition next_nodes
  (u : uconfig) : list ptree :=
  match u_node u with
  | talpha c _ _ => [c]
  | tbeta1 c _ _ _ => [c]
  | tbeta2 c _ _ _ => [c]
  | talt c1 c2 _ _ _ =>
      [alternate_choice (u_trail u) (u_node u) c1 c2]
  | tjump _ _ _ => jump_next_nodes (u_in_root u)
  end.

Lemma next_node_in_root :
  forall (u : uconfig) (y : ptree),
    In y (next_nodes u) -> y <=/ l_root Tl.
Proof.
  intros [trail x Hx] y Hin.
  destruct x as [c fs xi|c bt fs xi|c bt fs xi|c1 c2 bt fs xi|cs fs xi].
  - simpl in Hin.
    destruct Hin as [Hin|Hin]; [|contradiction].
    apply child_desceq with (y := talpha c fs xi).
    + simpl. exact (eq_sym Hin).
    + exact Hx.
  - simpl in Hin.
    destruct Hin as [Hin|Hin]; [|contradiction].
    apply child_desceq with (y := tbeta1 c bt fs xi).
    + simpl. exact (eq_sym Hin).
    + exact Hx.
  - simpl in Hin.
    destruct Hin as [Hin|Hin]; [|contradiction].
    apply child_desceq with (y := tbeta2 c bt fs xi).
    + simpl. exact (eq_sym Hin).
    + exact Hx.
  - simpl in Hin.
    destruct Hin as [Hin|Hin]; [|contradiction].
    rewrite <- Hin.
    destruct (alternate_choice_or trail (talt c1 c2 bt fs xi) c1 c2)
      as [Hchoice|Hchoice]; rewrite Hchoice.
    + apply child_desceq with (y := talt c1 c2 bt fs xi).
      * simpl. left. reflexivity.
      * exact Hx.
    + apply child_desceq with (y := talt c1 c2 bt fs xi).
      * simpl. right. reflexivity.
      * exact Hx.
  - simpl in Hin.
    apply (proj1 (jump_next_nodes_spec (x := tjump cs fs xi)
      Hx y (ltac:(simpl; trivial)))) in Hin.
    destruct Hin as [Hchild|Hvirtual].
    + apply (child_desceq y (y := tjump cs fs xi) (z := l_root Tl)).
      * exact Hchild.
      * exact Hx.
    + destruct Hvirtual as [c0 [Hc0 Hopt]].
      pose proof (virtual_target_opt_sound (x := tjump cs fs xi) Hx c0 Hopt)
        as [_ Hloop].
      destruct Hloop as [h [_ [_ [_ [Hyle _]]]]].
      exact Hyle.
Qed.

Lemma next_nodes_nodup :
  forall u,
    NoDup (next_nodes u).
Proof.
  intros [trail x Hx].
  destruct x.
  - simpl. constructor; [intros H; contradiction|constructor].
  - simpl. constructor; [intros H; contradiction|constructor].
  - simpl. constructor; [intros H; contradiction|constructor].
  - simpl. constructor; [intros H; contradiction|constructor].
  - simpl. apply NoDup_nodup.
Qed.

Lemma uconfig_ext :
  forall u v,
    u_trail u = u_trail v ->
    u_node u = u_node v ->
    u = v.
Proof.
  intros [trail1 node1 root1] [trail2 node2 root2] Htrail Hnode.
  simpl in Htrail, Hnode. subst trail2. subst node2.
  f_equal. apply proof_irrelevance.
Qed.

Fixpoint map_in
  {A B : Type}
  (l : list A)
  (f : forall x, In x l -> B)
  : list B :=
  match l as l0 return (forall x, In x l0 -> B) -> list B with
  | [] => fun _ => []
  | x :: xs => fun f0 =>
      f0 x (or_introl eq_refl) ::
      map_in xs (fun y Hy => f0 y (or_intror Hy))
  end f.

Lemma map_in_In_iff :
  forall (A B : Type) (l : list A)
    (f : forall x, In x l -> B) (z : B),
    In z (map_in l f) <->
    exists x (Hx : In x l), z = f x Hx.
Proof.
  intros A B l. induction l as [|x xs IH]; intros f z.
  - simpl. split.
    + contradiction.
    + intros [x [Hx _]]. contradiction.
  - simpl. split.
    + intros [Heq|Hin].
      * exists x, (or_introl eq_refl). exact (eq_sym Heq).
      * destruct (IH (fun y Hy => f y (or_intror Hy)) z) as [H _].
        destruct (H Hin) as [y [Hy Heq]].
        exists y, (or_intror Hy). exact Heq.
    + intros [y [Hy Heq]]. destruct Hy as [Heqxy|Hy].
      * subst y. left.
        exact (eq_sym Heq).
      * right. apply (proj2 (IH (fun y Hy => f y (or_intror Hy)) z)).
        exists y, Hy. exact Heq.
Qed.

Definition futr_list
  (u : uconfig) : list uconfig :=
  map_in
    (next_nodes u)
    (fun y Hy =>
      {| u_trail := u_trail u ++ [u_node u];
         u_node := y;
         u_in_root := next_node_in_root u y Hy |}).

Lemma psgu_iff_next_nodes :
  forall prev curr,
    psgu prev curr <->
    u_trail curr = u_trail prev ++ [u_node prev] /\
    In (u_node curr) (next_nodes prev).
Proof.
  intros prev curr. destruct prev as [trail x Hx].
  destruct curr as [trail' y Hy].
  destruct x as [c fs xi|c bt fs xi|c bt fs xi|c1 c2 bt fs xi|cs fs xi].
  - split.
    + intro H. destruct H as [Ht Hn Hj Ha]. split; [exact Ht|].
      simpl. specialize (Hn (fun H => H)).
      simpl in Hn. now left.
    + intros [Ht Hin]. constructor; simpl in *.
      * exact Ht.
      * intro Hdummy. simpl in Hin. destruct Hin as [Hin|Hin].
        -- exact (eq_sym Hin).
        -- contradiction.
      * intro H. contradiction.
      * intros c1' c2' bt' fs' phi' Heq. inversion Heq.
  - split.
    + intro H. destruct H as [Ht Hn Hj Ha]. split; [exact Ht|].
      simpl. specialize (Hn (fun H => H)). simpl in Hn. now left.
    + intros [Ht Hin]. constructor; simpl in *.
      * exact Ht.
      * intro Hdummy. simpl in Hin. destruct Hin as [Hin|Hin].
        -- exact (eq_sym Hin).
        -- contradiction.
      * intro H. contradiction.
      * intros c1' c2' bt' fs' phi' Heq. inversion Heq.
  - split.
    + intro H. destruct H as [Ht Hn Hj Ha]. split; [exact Ht|].
      simpl. specialize (Hn (fun H => H)). simpl in Hn. now left.
    + intros [Ht Hin]. constructor; simpl in *.
      * exact Ht.
      * intro Hdummy. simpl in Hin. destruct Hin as [Hin|Hin].
        -- exact (eq_sym Hin).
        -- contradiction.
      * intro H. contradiction.
      * intros c1' c2' bt' fs' phi' Heq. inversion Heq.
  - split.
    + intro H. destruct H as [Ht Hn Hj Ha]. split; [exact Ht|].
      simpl. specialize (Ha c1 c2 bt fs xi eq_refl).
      left. exact (eq_sym Ha).
    + intros [Ht Hin]. constructor; simpl in *.
      * exact Ht.
      * intro Hdummy. destruct Hin as [Hin|Hin].
        -- unfold is_child. simpl. rewrite <- Hin.
           exact (alternate_choice_or trail (talt c1 c2 bt fs xi) c1 c2).
        -- contradiction.
      * intro H. contradiction.
      * intros c1' c2' bt' fs' phi' Heq. inversion Heq.
        subst c1'; subst c2'; subst bt'; subst fs'; subst phi'.
        destruct Hin as [Hin|Hin]; [exact (eq_sym Hin)|contradiction].
  - split.
    + intro H. destruct H as [Ht Hn Hj Ha]. split; [exact Ht|].
      change (In y (jump_next_nodes (x := tjump cs fs xi) Hx)).
      apply (proj2 (jump_next_nodes_spec (x := tjump cs fs xi)
        Hx y (ltac:(simpl; trivial)))).
      apply Hj. simpl. trivial.
    + intros [Ht Hin]. constructor; simpl in *.
      * exact Ht.
      * intro H. contradiction.
      * intro H. change (In y (jump_next_nodes (x := tjump cs fs xi) Hx)) in Hin.
        apply (proj1 (jump_next_nodes_spec (x := tjump cs fs xi)
          Hx y (ltac:(simpl; trivial)))). exact Hin.
      * intros c1' c2' bt' fs' phi' Heq. inversion Heq.
Qed.

Lemma futr_list_in_iff :
  forall u v,
    In v (futr_list u) <->
    u_trail v = u_trail u ++ [u_node u] /\
    In (u_node v) (next_nodes u).
Proof.
  intros u v. unfold futr_list.
  rewrite (map_in_In_iff (next_nodes u)
    (fun y Hy =>
      {| u_trail := u_trail u ++ [u_node u];
         u_node := y;
         u_in_root := next_node_in_root u y Hy |}) v).
  split.
  - intros [y [Hy Heq]]. subst v. simpl. split; [reflexivity|exact Hy].
  - intros [Htrail Hnode].
    assert (Hv : v =
      {| u_trail := u_trail u ++ [u_node u];
         u_node := u_node v;
         u_in_root := next_node_in_root u (u_node v) Hnode |}).
    { apply uconfig_ext; simpl; [exact Htrail|reflexivity]. }
    exists (u_node v), Hnode. exact Hv.
Qed.

Lemma futr_list_spec :
  forall u v,
    In v (futr_list u) <-> psgu u v.
Proof.
  intros u v. rewrite futr_list_in_iff. exact (iff_sym (psgu_iff_next_nodes u v)).
Qed.

Lemma futr_list_nodup :
  forall u,
    NoDup (futr_list u).
Proof.
  intros u.
  assert (Hmap : forall (l : list ptree)
    (f : forall x, In x l -> uconfig),
    NoDup l ->
    (forall x Hx y Hy, f x Hx = f y Hy -> x = y) ->
    NoDup (map_in l f)).
  {
    intros l. induction l as [|x xs IH]; intros f Hnodup Hinj.
    - constructor.
    - simpl in Hnodup. inversion Hnodup as [| x0 xs0 Hnotin Hrest].
      constructor.
      + intro Htail. apply Hnotin.
        destruct (proj1 (map_in_In_iff xs
          (fun y Hy => f y (or_intror Hy)) (f x (or_introl eq_refl))) Htail)
          as [y [Hy Heq]].
        apply Hinj in Heq. rewrite Heq. exact Hy.
      + apply IH; [exact Hrest|].
        intros x' Hx' y Hy' Heq. apply Hinj in Heq. exact Heq.
  }
  apply Hmap with (l := next_nodes u)
    (f := fun y Hy =>
      {| u_trail := u_trail u ++ [u_node u];
         u_node := y;
         u_in_root := next_node_in_root u y Hy |}).
  - apply next_nodes_nodup.
  - intros x Hx y Hy Heq. simpl in Heq. now inversion Heq.
Qed.

Definition futr_property
  (u : uconfig)
  (lfutr : list uconfig) : Prop :=
  NoDup lfutr /\
  forall v, In v lfutr <-> psgu u v.

Definition curr_lfutr
  (u : uconfig) : { lfutr : list uconfig | futr_property u lfutr }.
Proof.
  refine (exist _ (futr_list u) _).
  split.
  - apply futr_list_nodup.
  - apply futr_list_spec.
Defined.

Lemma curr_lfutr_value :
  forall u,
    proj1_sig (curr_lfutr u) = futr_list u.
Proof.
  intro u. reflexivity.
Qed.

Lemma temporary_jump_child_nonempty :
  forall s,
    temporary_jump_child s <> [].
Proof.
  intro s.
  unfold temporary_jump_child.
  destruct (unenext (s_G s)) as [|phi L].
  - discriminate.
  - simpl. discriminate.
Qed.

Lemma blocked_virtual_target_in :
  forall (x : ptree)
         (Hx : x <=/ l_root Tl)
         (c : doseqt)
         (Hb : blocked_candidate x c),
    In
      (virtual_target_of (x := x) (c := c) Hx Hb)
      (virtual_targets (x := x) Hx).
Proof.
  intros x Hx c Hb.
  apply virtual_targets_spec.
  unfold virtual_step.
  exists c.
  split.
  - exact (proj1 (proj2 Hb)).
  - apply virtual_target_opt_blocked.
Qed.

Lemma unblocked_candidate_real_child :
  forall (x : ptree)
         (Hx : x <=/ l_root Tl)
         (c : doseqt),
    t_isjump x ->
    In c (temporary_jump_child (t_dose x)) ->
    ~ blocked_candidate x c ->
    exists y,
      is_child y x /\
      t_dose y = c.
Proof.
  intros x Hx c Hjump Hc Hnb.

  pose proof
    (@l_desceq_proper Tl gpt x Hx) as Hp.

  pose proof (@downward_ok x Hp) as Hd.

  destruct x as
    [a fs xi
    |a bt fs xi
    |a bt fs xi
    |a b bt fs xi
    |cs fs xi];
    simpl in Hjump; try contradiction.

  change
    (map t_dose cs =
      jump_child (t_dose (tjump cs fs xi)))
    in Hd.

  assert (Hreal :
    In c (jump_child (t_dose (tjump cs fs xi)))).
  {
    unfold jump_child.
    apply filter_In.
    split.
    - exact Hc.
    - unfold jump_child_blocked.
      destruct
        (get_blocker_G (s_G c)
          (t_dose (tjump cs fs xi)))
        as [[h [Hhin Heq]] | Hno].
      + exfalso.
        apply Hnb.
        split.
        * exact Hjump.
        * split.
          -- exact Hc.
          -- exists h. split; assumption.
      + reflexivity.
  }

  rewrite <- Hd in Hreal.
  apply in_map_iff in Hreal.
  destruct Hreal as [y [Hy Hiny]].

  exists y.
  split.
  - simpl. exact Hiny.
  - exact Hy.
Qed.

Lemma jump_next_nodes_nonempty :
  forall (x : ptree)
         (Hx : x <=/ l_root Tl),
    t_isjump x ->
    jump_next_nodes Hx <> [].
Proof.
  intros x Hx Hjump Hnil.

  pose proof
    (temporary_jump_child_nonempty (t_dose x)) as Hne.

  destruct (temporary_jump_child (t_dose x))
    as [|c cs] eqn:Htmp.
  - apply Hne. reflexivity.
  - assert (Hc : In c (temporary_jump_child (t_dose x))).
    {
      rewrite Htmp.
      simpl. auto.
    }

    assert (Hex : exists y, In y (jump_next_nodes Hx)).
    {
      destruct (blocked_candidate_dec x c) as [Hb | Hnb].

      - exists (virtual_target_of (x := x) (c := c) Hx Hb).
        apply jump_next_nodes_spec; [exact Hjump|].
        right.
        unfold virtual_step.
        exists c.
        split.
        + exact Hc.
        + apply virtual_target_opt_blocked.

      - destruct
          (@unblocked_candidate_real_child x Hx c Hjump Hc Hnb)
          as [y [Hy Heq]].
        exists y.
        apply jump_next_nodes_spec; [exact Hjump|].
        left. exact Hy.
    }

    destruct Hex as [y Hy].
    rewrite Hnil in Hy.
    contradiction.
Qed.

Lemma next_nodes_nonempty :
  forall u,
    next_nodes u <> [].
Proof.
  intros [trail x Hx].
  destruct x as
    [c fs xi
    |c bt fs xi
    |c bt fs xi
    |c1 c2 bt fs xi
    |cs fs xi].
  - discriminate.
  - discriminate.
  - discriminate.
  - discriminate.
  - change
      (jump_next_nodes
        (x := tjump cs fs xi) Hx <> []).
    apply jump_next_nodes_nonempty.
    simpl. exact I.
Qed.

Lemma futr_list_nonempty :
  forall u,
    futr_list u <> [].
Proof.
  intros u Hnil.
  pose proof (next_nodes_nonempty u) as Hne.

  destruct (next_nodes u) as [|y ys] eqn:Hnext.
  - apply Hne. reflexivity.
  - assert (Hy : In y (next_nodes u)).
    {
      rewrite Hnext.
      left. reflexivity.
    }

    pose (v :=
      {| u_trail := u_trail u ++ [u_node u];
         u_node := y;
         u_in_root := @next_node_in_root u y Hy |}).

    assert (Hv : In v (futr_list u)).
    {
      apply futr_list_in_iff.
      split.
      - reflexivity.
      - exact Hy.
    }

    rewrite Hnil in Hv.
    contradiction.
Qed.

Lemma curr_lfutr_nonempty :
  forall u,
    proj1_sig (curr_lfutr u) <> [].
Proof.
  intro u.
  rewrite curr_lfutr_value.
  apply futr_list_nonempty.
Qed.

Definition choose_futr
  (u : uconfig)
  : {v : uconfig | psgu u v}.
Proof.
  destruct (futr_list u) as [|v vs] eqn:Hf.
  - exfalso.
    apply (futr_list_nonempty u).
    exact Hf.
  - exists v.
    apply futr_list_spec.
    rewrite Hf.
    left. reflexivity.
Defined.

Definition choose_futr_at
  (u : uconfig)
  (i : nat) : uconfig :=
  match nth_error (futr_list u) i with
  | Some v => v
  | None => proj1_sig (choose_futr u)
  end.

Lemma choose_futr_at_spec :
  forall u i,
    psgu u (choose_futr_at u i).
Proof.
  intros u i.
  unfold choose_futr_at.
  destruct (nth_error (futr_list u) i)
    as [v|] eqn:Hnth.
  - apply futr_list_spec.
    eapply nth_error_In.
    exact Hnth.
  - exact (proj2_sig (choose_futr u)).
Qed.

Lemma choose_futr_at_complete :
  forall u v,
    psgu u v ->
    exists i, choose_futr_at u i = v.
Proof.
  intros u v H.
  apply futr_list_spec in H.
  apply In_nth_error in H.
  destruct H as [i Hi].
  exists i.
  unfold choose_futr_at.
  rewrite Hi.
  reflexivity.
Qed.

(** Infinite runs and their constructive generation. *)

Definition urun : Type :=
  nat -> uconfig.

Definition valid_run
  (r : urun) : Prop :=
  forall n,
    psgu (r n) (r (S n)).

Definition run_from
  (u : uconfig)
  (r : urun) : Prop :=
  r 0 = u /\ valid_run r.

Fixpoint unravel_run
  (u : uconfig)
  (choice : nat -> nat)
  (n : nat) {struct n} : uconfig :=
  match n with
  | 0 => u
  | S k =>
      choose_futr_at
        (unravel_run u choice k)
        (choice k)
  end.

Lemma unravel_run_valid :
  forall u choice,
    run_from u (unravel_run u choice).
Proof.
  intros u choice.
  split.
  - reflexivity.
  - unfold valid_run.
    intro n.
    change
      (psgu
        (unravel_run u choice n)
        (choose_futr_at
          (unravel_run u choice n)
          (choice n))).
    apply choose_futr_at_spec.
Qed.

Definition run_exists
  (u : uconfig)
  : {r : urun | run_from u r}.
Proof.
  exists (unravel_run u (fun _ => 0)).
  apply unravel_run_valid.
Defined.

Definition infinite_unravelling
  (u : uconfig) : urun -> Prop :=
  fun r => run_from u r.

Definition root_config : uconfig.
Proof.
  refine
    {| u_trail := [];
       u_node := l_root Tl |}.
  apply desceq_refl.
Defined.

Definition unravel_root : urun -> Prop :=
  infinite_unravelling root_config.

(** Infinite runs in the finite tableau. *)
Definition recurring (r : urun) (x : ptree) : Prop :=
  forall N, exists n, N <= n /\ u_node (r n) = x.

Lemma run_node_proper : forall (r : urun) n, proper (u_node (r n)).
Proof. intros. apply (l_desceq_proper gpt), u_in_root. Qed.

Lemma run_node_finite : forall (r : urun) n,
  In (u_node (r n)) (all_nodes (l_root Tl)).
Proof. intros. apply desceq_in_all_nodes, u_in_root. Qed.

Lemma finite_infinite_choice : forall (A : Type) (l : list A)
  (R : nat -> A -> Prop),
  (forall N, exists n x, N <= n /\ In x l /\ R n x) ->
  exists x, In x l /\ forall N, exists n, N <= n /\ R n x.
Proof.
  intros A l. induction l as [|a l IH]; intros R H.
  - destruct (H 0) as [n [x [_ [[] _]]]].
  - destruct (classic (forall N, exists n, N <= n /\ R n a)) as [Ha|Ha].
    + exists a. split; [now left|exact Ha].
    + apply not_all_ex_not in Ha. destruct Ha as [M HM].
      assert (Htail : forall N, exists n x, N <= n /\ In x l /\ R n x).
      { intro N. destruct (H (Nat.max N M)) as [n [x [Hn [Hin HR]]]].
        destruct Hin as [Heq|Hin].
        - subst x. exfalso. apply HM. exists n. split; [lia|assumption].
        - exists n, x. repeat split; try assumption; lia. }
      destruct (IH R Htail) as [x [Hx HR]]. exists x. split; [now right|exact HR].
Qed.

Lemma run_has_infinitely_recurring_node : forall r,
  exists x, recurring r x.
Proof.
  intro r. destruct (@finite_infinite_choice ptree (all_nodes (l_root Tl))
    (fun n x => u_node (r n) = x)) as [x [_ Hx]].
  - intro N. exists N, (u_node (r N)). repeat split; auto using run_node_finite.
  - exists x. exact Hx.
Qed.

Lemma nonrecurring_eventually_absent : forall r x,
  ~ recurring r x -> exists N, forall n, N <= n -> u_node (r n) <> x.
Proof.
  intros r x H. unfold recurring in H. apply not_all_ex_not in H.
  destruct H as [N H]. exists N. intros n Hn Heq. apply H. now exists n.
Qed.

Lemma eventually_only_recurring : forall r,
  exists N, forall n, N <= n -> recurring r (u_node (r n)).
Proof.
  intro r.
  assert (H : forall l : list ptree, exists N, forall n x,
    N <= n -> In x l -> u_node (r n) = x -> recurring r x).
  { induction l as [|x l [N HN]].
    - exists 0. intros n x Hn [].
    - destruct (classic (recurring r x)) as [Hx|Hx].
      + exists N. intros n y Hn [Heq|Hy] Hny; [subst; assumption|eauto].
      + destruct (nonrecurring_eventually_absent Hx) as [M HM].
        exists (Nat.max N M). intros n y Hn [Heq|Hy] Hny.
        * subst y. exfalso. apply (HM n); [lia|assumption].
        * apply (HN n y); [lia|exact Hy|exact Hny]. }
  destruct (H (all_nodes (l_root Tl))) as [N HN]. exists N.
  intros n Hn. eapply HN; eauto using run_node_finite.
Qed.

Lemma recurring_successor : forall r x,
  recurring r x -> exists y, recurring r y /\
    forall N, exists n, N <= n /\ u_node (r n) = x /\ u_node (r (S n)) = y.
Proof.
  intros r x Hx.
  destruct (@finite_infinite_choice ptree (all_nodes (l_root Tl))
    (fun n y => u_node (r n) = x /\ u_node (r (S n)) = y)) as [y [_ Hy]].
  - intro N. destruct (Hx N) as [n [Hn Hnx]].
    exists n, (u_node (r (S n))). repeat split; auto using run_node_finite.
  - exists y. split; [|exact Hy]. intro N.
    destruct (Hy N) as [n [Hn [_ Hny]]]. exists (S n). split; [lia|assumption].
Qed.

Lemma run_eventually_jump : forall r, valid_run r ->
  forall i, exists j, i <= j /\ t_isjump (u_node (r j)).
Proof.
  intros r Hr.
  assert (H : forall k i, tree_size (u_node (r i)) <= k ->
    exists j, i <= j /\ t_isjump (u_node (r j))).
  { induction k as [|k IH]; intros i Hsize.
    - destruct (u_node (r i)); simpl in Hsize; lia.
    - destruct (t_isstate_dec (u_node (r i))) as [Hj|Hj].
      + exists i. split; [lia|exact Hj].
      + pose proof (sgu_nonjump (Hr i) Hj) as Hchild.
        pose proof (child_lt_tree_size Hchild) as Hlt.
        destruct (IH (S i)) as [j [Hij Hj']]; [lia|].
        exists j. split; [lia|assumption]. }
  intro i. apply (H (tree_size (u_node (r i))) i). lia.
Qed.

Lemma jump_step_core : forall u v, psgu u v -> t_isjump (u_node u) ->
  core_node (u_node v) (l_root Tl).
Proof.
  intros u v Hstep Hj. destruct (sgu_jump Hstep Hj) as [Hch|[c [_ Hc]]].
  - exists (u_node u). repeat split; auto using u_in_root.
  - apply virtual_target_opt_sound in Hc.
    destruct Hc as [_ [h [_ [_ [_ [_ [Hcore _]]]]]]]. exact Hcore.
Qed.

Lemma run_has_recurring_core : forall r, valid_run r ->
  exists x, recurring r x /\ core_node x (l_root Tl).
Proof.
  intros r Hr.
  destruct (@finite_infinite_choice ptree (all_nodes (l_root Tl))
    (fun n x => u_node (r n) = x /\ core_node x (l_root Tl)))
    as [x [_ Hx]].
  - intro N. destruct (run_eventually_jump Hr N) as [j [Hj Hjump]].
    exists (S j), (u_node (r (S j))). repeat split; auto using run_node_finite; try lia.
    eapply jump_step_core; eauto.
  - exists x. split.
    + intro N. destruct (Hx N) as [n [Hn [Heq _]]]. now exists n.
    + destruct (Hx 0) as [n [_ [_ Hcore]]]. exact Hcore.
Qed.

Lemma least_nat_witness : forall P : nat -> Prop,
  (exists n, P n) -> exists n, P n /\ forall m, P m -> n <= m.
Proof.
  intros P [n Hn]. revert Hn.
  induction n using (well_founded_induction Nat.lt_wf_0).
  intro Hn. destruct (classic (exists m, m < n /\ P m)) as [[m [Hmn Hm]]|Hmin].
  - exact (H m Hmn Hm).
  - exists n. split; [assumption|]. intros m Hm.
    destruct (le_dec n m); [assumption|]. exfalso. apply Hmin. exists m. split; [lia|assumption].
Qed.

(** Fairness follows from the stored trail, not from an extra path axiom. *)
Lemma trail_count_step : forall r, valid_run r -> forall n x,
  count_occ ptree_eqdec (u_trail (r (S n))) x =
  count_occ ptree_eqdec (u_trail (r n)) x +
    (if ptree_eqdec (u_node (r n)) x then 1 else 0).
Proof.
  intros r Hr n x. rewrite (sgu_trail_eq (Hr n)), count_occ_app.
  simpl. destruct (ptree_eqdec (u_node (r n)) x); reflexivity.
Qed.

Lemma trail_count_interval : forall r, valid_run r -> forall i j x,
  i <= j -> (forall k, i <= k < j -> u_node (r k) <> x) ->
  count_occ ptree_eqdec (u_trail (r j)) x =
  count_occ ptree_eqdec (u_trail (r i)) x.
Proof.
  intros r Hr i j. induction j as [|j IH]; intros x Hij Hnone.
  - assert (i = 0) by lia. now subst i.
  - destruct (Nat.eq_dec i (S j)) as [->|Hneq]; [reflexivity|].
    rewrite (trail_count_step Hr).
    destruct (ptree_eqdec (u_node (r j)) x) as [Heq|Hne].
    + exfalso. apply (Hnone j); [lia|assumption].
    + rewrite (IH x); [lia|lia|]. intros k Hk. apply Hnone. lia.
Qed.

Lemma recurring_next_visit : forall r x i, recurring r x ->
  exists j, i < j /\ u_node (r j) = x /\
    forall k, i < k < j -> u_node (r k) <> x.
Proof.
  intros r x i Hx.
  destruct (least_nat_witness (fun j => i < j /\ u_node (r j) = x))
    as [j [[Hij Hj] Hmin]].
  - destruct (Hx (S i)) as [j [Hj Heq]]. exists j. split; [lia|assumption].
  - exists j. repeat split; try assumption.
    intros k Hk Heq. assert (j <= k) by (apply Hmin; split; [lia|assumption]). lia.
Qed.

Lemma trail_count_consecutive_visits : forall r, valid_run r -> forall x i j,
  u_node (r i) = x -> i < j ->
  (forall k, i < k < j -> u_node (r k) <> x) ->
  count_occ ptree_eqdec (u_trail (r j)) x =
  S (count_occ ptree_eqdec (u_trail (r i)) x).
Proof.
  intros r Hr x i j Hi Hij Hnone.
  rewrite (trail_count_interval Hr (i := S i) (j := j) (x := x)).
  - rewrite (trail_count_step Hr), Hi.
    destruct (ptree_eqdec x x); [lia|contradiction].
  - lia.
  - intros k Hk. apply Hnone. lia.
Qed.

Lemma even_successor_flip : forall n, even (S n) = negb (even n).
Proof.
  assert (H : forall n, even (S n) = negb (even n) /\
    even (S (S n)) = even n).
  { induction n as [|n [H1 H2]]; simpl in *; auto.
    split; [rewrite H1; now destruct (even n)|reflexivity]. }
  intro n. exact (proj1 (H n)).
Qed.

Lemma infinite_alt_fairness : forall r, valid_run r -> forall c1 c2 bt fs xi,
  recurring r (talt c1 c2 bt fs xi) ->
  recurring r c1 /\ recurring r c2.
Proof.
  intros r Hr c1 c2 bt fs xi Hx.
  assert (Hboth : forall N, exists i j, N <= i /\ N <= j /\
    u_node (r i) = c1 /\ u_node (r j) = c2).
  { intro N. destruct (Hx N) as [i [Hi Hix]].
    destruct (recurring_next_visit i Hx) as [j [Hij [Hjx Hnone]]].
    pose proof (sgu_alt_choice (Hr i) Hix) as Hci.
    pose proof (sgu_alt_choice (Hr j) Hjx) as Hcj.
    rewrite Hix in Hci. rewrite Hjx in Hcj.
    unfold alternate_choice in Hci, Hcj.
    rewrite (trail_count_consecutive_visits Hr Hix Hij Hnone), even_successor_flip in Hcj.
    destruct (even (count_occ ptree_eqdec (u_trail (r i)) (talt c1 c2 bt fs xi)));
      simpl in Hci, Hcj.
    - exists (S i), (S j). repeat split; try assumption; lia.
    - exists (S j), (S i). repeat split; try assumption; lia. }
  split; intro N; destruct (Hboth N) as [i [j [Hi [Hj [Hci Hcj]]]]].
  - exists i. auto.
  - exists j. auto.
Qed.

(** Eventuality obligations through propositional expansion. *)
Definition until_formula (universal : bool) (phi psi : nnf) : nnf :=
  if universal then aunt phi psi else eunt phi psi.
Definition until_next (universal : bool) (theta : nnf) : nnf :=
  if universal then anext theta else enext theta.
Definition until_pending (universal : bool) (phi psi : nnf) (G : list nnf) : Prop :=
  let theta := until_formula universal phi psi in
  In theta G \/ In (and phi (until_next universal theta)) G \/
  In (until_next universal theta) G.

Lemma pending_alpha : forall b phi psi xi s,
  nnf_isalpha xi -> until_pending b phi psi (s_G s) ->
  until_pending b phi psi (s_G (alpha_child xi s)).
Proof.
  intros b phi psi xi s Hxi HP. destruct b;
    unfold until_pending, until_formula, until_next in *; simpl in *;
    destruct HP as [HP|[HP|HP]].
  all: match type of HP with In ?theta _ => destruct (nnf_eqdec theta xi) as [Heq|Hneq] end.
  all: try (subst xi; simpl in Hxi; contradiction).
  all: try (subst xi; simpl; tauto).
  all: unfold alpha_child; simpl;
    assert (HH : In _ (remove_nnf xi (s_G s))) by
      (apply in_in_remove; [exact Hneq|exact HP]); tauto.
Qed.

Lemma pending_beta1 : forall b phi psi xi s,
  nnf_isbeta xi -> until_pending b phi psi (s_G s) ->
  ~ In psi (s_G (beta1_child xi s)) ->
  until_pending b phi psi (s_G (beta1_child xi s)).
Proof.
  intros b phi psi xi s Hxi HP Hno. destruct b;
    unfold until_pending, until_formula, until_next in *; simpl in *;
    destruct HP as [HP|[HP|HP]].
  all: match type of HP with In ?theta _ => destruct (nnf_eqdec theta xi) as [Heq|Hneq] end.
  all: try (subst xi; simpl in Hxi; contradiction).
  all: try (subst xi; exfalso; apply Hno; simpl; auto).
  all: unfold beta1_child; simpl;
    assert (HH : In _ (remove_nnf xi (s_G s))) by
      (apply in_in_remove; [exact Hneq|exact HP]); tauto.
Qed.

Lemma pending_beta2 : forall b phi psi xi s,
  nnf_isbeta xi -> until_pending b phi psi (s_G s) ->
  until_pending b phi psi (s_G (beta2_child xi s)).
Proof.
  intros b phi psi xi s Hxi HP. destruct b;
    unfold until_pending, until_formula, until_next in *; simpl in *;
    destruct HP as [HP|[HP|HP]].
  all: match type of HP with In ?theta _ => destruct (nnf_eqdec theta xi) as [Heq|Hneq] end.
  all: try (subst xi; simpl in Hxi; contradiction).
  all: try (subst xi; simpl; tauto).
  all: unfold beta2_child; simpl;
    assert (HH : In _ (remove_nnf xi (s_G s))) by
      (apply in_in_remove; [exact Hneq|exact HP]); tauto.
Qed.

Lemma pending_nonjump_child : forall b phi psi x y,
  proper x -> ~ t_isjump x -> is_child y x ->
  until_pending b phi psi (t_G x) -> ~ In psi (t_G y) ->
  until_pending b phi psi (t_G y).
Proof.
  intros b phi psi x y Hp Hnj Hch HP Hno.
  pose proof (prinform_ok Hp) as Hprin.
  pose proof (downward_ok Hp) as Hd.
  destruct x as [c fs xi|c bt fs xi|c bt fs xi|c1 c2 bt fs xi|cs fs xi];
    simpl in Hch, Hnj, Hprin, Hd; try contradiction.
  - subst y. unfold t_G in *. rewrite Hd in *. eapply pending_alpha; eauto.
  - subst y. unfold t_G in *. rewrite Hd in *. eapply pending_beta1; eauto.
  - subst y. unfold t_G in *. rewrite Hd in *. eapply pending_beta2; eauto.
  - destruct Hd as [H1 H2]. destruct Hch as [-> | ->]; unfold t_G in *.
    + rewrite H1 in *. eapply pending_beta1; eauto.
    + rewrite H2 in *. eapply pending_beta2; eauto.
Qed.

Lemma pending_jump_next : forall b phi psi x,
  proper x -> t_isjump x -> until_pending b phi psi (t_G x) ->
  In (until_next b (until_formula b phi psi)) (t_G x).
Proof.
  intros b phi psi x Hp Hj HP. destruct b;
    unfold until_pending, until_formula, until_next in *; simpl in *;
    destruct HP as [HP|[HP|HP]]; try assumption;
    destruct (jump_only_atomic Hp Hj _ HP) as [Hbad|Hbad]; contradiction.
Qed.

Lemma temporary_child_anext : forall s c theta,
  In c (temporary_jump_child s) -> In (anext theta) (s_G s) -> In theta (s_G c).
Proof.
  intros s c theta Hc Htheta. apply in_anext_in_unanext in Htheta.
  unfold temporary_jump_child in Hc. destruct (unenext (s_G s)) as [|a l].
  - destruct Hc as [<-|[]]. exact Htheta.
  - apply in_map_iff in Hc. destruct Hc as [xi [<- _]]. now right.
Qed.

Lemma real_jump_candidate : forall x y, proper x -> t_isjump x -> is_child y x ->
  In (t_dose y) (temporary_jump_child (t_dose x)).
Proof.
  intros x y Hp Hj Hch. pose proof (downward_ok Hp) as Hd.
  destruct x; try contradiction. simpl in Hch.
  apply jump_child_In_temporary. change (map t_dose l = jump_child (t_dose (tjump l f n))) in Hd.
  rewrite <- Hd. apply in_map. exact Hch.
Qed.

Lemma virtual_step_Gamma : forall x Hx y,
  virtual_step (x := x) Hx y -> exists c,
  In c (temporary_jump_child (t_dose x)) /\ eqset (t_G y) (s_G c).
Proof.
  intros x Hx y [c [Hc Hv]]. exists c. split; [assumption|].
  apply virtual_target_opt_sound in Hv.
  destruct Hv as [_ [h [_ [Hhc [_ [_ [_ [Hyh _]]]]]]]].
  eapply eqset_tran; eauto.
Qed.

Lemma au_pending_step : forall phi psi u v,
  psgu u v -> until_pending true phi psi (t_G (u_node u)) ->
  ~ In psi (t_G (u_node v)) -> until_pending true phi psi (t_G (u_node v)).
Proof.
  intros phi psi u v Hstep HP Hno.
  pose proof (l_desceq_proper gpt (u_in_root u)) as Hp.
  destruct (t_isstate_dec (u_node u)) as [Hj|Hj].
  - pose proof (pending_jump_next Hp Hj HP) as Hnext.
    left. destruct (sgu_jump Hstep Hj) as [Hch|Hv].
    + eapply temporary_child_anext; [eapply real_jump_candidate; eauto|exact Hnext].
    + destruct (virtual_step_Gamma Hv) as [c [Hc Heq]].
      apply (proj2 Heq). eapply temporary_child_anext; eauto.
  - eapply pending_nonjump_child; eauto using sgu_nonjump.
Qed.

Lemma au_unfulfilled_gamma_persistence : forall r, valid_run r -> forall i phi psi,
  In (aunt phi psi) (t_G (u_node (r i))) ->
  (forall j, i <= j -> ~ In psi (t_G (u_node (r j)))) ->
  forall j, i <= j -> until_pending true phi psi (t_G (u_node (r j))).
Proof.
  intros r Hr i phi psi Hi Hno. apply induction_from_rank.
  - now left.
  - intros j Hj HP. eapply au_pending_step; [apply Hr|exact HP|apply Hno; lia].
Qed.

Lemma au_unfulfilled_state_anext : forall r, valid_run r -> forall i phi psi,
  In (aunt phi psi) (t_G (u_node (r i))) ->
  (forall j, i <= j -> ~ In psi (t_G (u_node (r j)))) ->
  forall j, i <= j -> t_isjump (u_node (r j)) ->
  In (anext (aunt phi psi)) (t_G (u_node (r j))).
Proof.
  intros r Hr i phi psi Hi Hno j Hij Hj.
  apply (pending_jump_next (b := true) (phi := phi) (psi := psi)); eauto using run_node_proper, au_unfulfilled_gamma_persistence.
Qed.

(** Alignment of blocking witnesses uses regularity of the history. *)
Lemma history_matching_unique : forall (H : list (list nnf * nat)) h1 h2 D,
  NoDupA (@eqset nnf) (map fst H) ->
  In h1 H -> In h2 H -> eqset (fst h1) D -> eqset (fst h2) D -> h1 = h2.
Proof.
  induction H as [|h H IH]; intros h1 h2 D Hnd H1 H2 E1 E2; [contradiction|].
  inversion Hnd as [|a l Hnot Htail]; subst.
  destruct H1 as [<-|H1]; destruct H2 as [<-|H2]; auto.
  - exfalso. apply Hnot. apply InA_alt. exists (fst h2). split.
    + eapply eqset_tran; [exact E1|now apply eqset_sym].
    + apply in_map. exact H2.
  - exfalso. apply Hnot. apply InA_alt. exists (fst h1). split.
    + eapply eqset_tran; [exact E2|now apply eqset_sym].
    + apply in_map. exact H1.
  - eapply IH; eauto.
Qed.

Lemma get_blocked_jump_contains : forall s candidates c h,
  regular s -> In c candidates -> In h (s_H s) -> eqset (fst h) (s_G c) ->
  In h (get_blocked_jump s candidates).
Proof.
  intros s candidates. induction candidates as [|d ds IH]; intros c h Hreg Hc Hh Heq;
    [contradiction|]. simpl.
  destruct (get_blocker_G (s_G d) s) as [[h' [Hh' Heq']]|Hnone].
  - destruct Hc as [<-|Hc].
    + left. symmetry. eapply history_matching_unique; eauto using nodup_H.
    + right. eapply IH; eauto.
  - destruct Hc as [<-|Hc].
    + exfalso. apply Hnone. apply InA_alt. exists (fst h). split.
      * now apply eqset_sym.
      * apply in_map. assumption.
    + eapply IH; eauto.
Qed.

Lemma blocker_level_eq_virtual_target_level : forall x Hx c y h,
  virtual_target_opt (x := x) Hx c = Some y ->
  In h (t_H x) -> eqset (fst h) (s_G c) ->
  snd h = length (t_H y).
Proof.
  intros x Hx c y h Hv Hh Heq.
  apply virtual_target_opt_sound in Hv.
  destruct Hv as [_ [h' [Hh' [Heq' [_ [_ [_ [_ Hlen]]]]]]]].
  assert (h = h') by (eapply history_matching_unique; eauto;
    exact (nodup_H (pfdownseqt (l_desceq_proper gpt Hx)))).
  subst h. symmetry. assumption.
Qed.

Lemma nonjump_child_history_equal : forall x y,
  proper x -> ~ t_isjump x -> is_child y x -> t_H y = t_H x.
Proof.
  intros x y Hp Hj Hch. pose proof (downward_ok Hp) as Hd.
  destruct x; simpl in Hch, Hj, Hd; try contradiction;
    unfold t_H; try (subst y; rewrite Hd; reflexivity).
  destruct Hd as [H1 H2]. destruct Hch as [-> | ->];
    [rewrite H1|rewrite H2]; reflexivity.
Qed.

Lemma jump_child_history_shape : forall x y,
  proper x -> t_isjump x -> is_child y x ->
  t_H y = (t_G y, S (length (t_H x))) :: t_H x.
Proof.
  intros x y Hp Hj Hch.
  apply temporary_jump_child_history_shape. eapply real_jump_candidate; eauto.
Qed.

(** Lookup, minimum, exclusion, and the two jump aggregators. *)
Lemma uev_lookup_sound :
  forall (phi : nnf) (u : list (nnf * nat)) n,
    uev_lookup phi u = Some n ->
    In (phi, n) u.
Proof.
  intros phi u.
  induction u as [|[psi m] us IH]; intros n H.
  - simpl in H. discriminate.
  - simpl in H.
    destruct (nnf_eqdec phi psi) as [Heq | Hneq].
    + inversion H; subst.
      left. subst. reflexivity.
    + right.
      apply IH.
      exact H.
Qed.

Lemma uev_min_source :
  forall (f g : list (nnf * nat))
         (theta : nnf) (k : nat),
    In (theta, k) (uev_min f g) ->
    exists n m,
      In (theta, n) f /\
      In (theta, m) g /\
      k = Nat.min n m.
Proof.
  induction f as [|[phi n] fs IH];
    intros g theta k Hin.

  - simpl in Hin.
    contradiction.

  - simpl in Hin.
    destruct (uev_lookup phi g) as [m|] eqn:Hg.

    + destruct Hin as [Heq | Hrest].
      * inversion Heq; subst.
        exists n, m.
        split.
        -- left. reflexivity.
        -- split.
           ++ apply uev_lookup_sound.
              exact Hg.
           ++ reflexivity.

      * destruct (IH g theta k Hrest)
          as [n' [m' [Hf [Hg' Hmin]]]].
        exists n', m'.
        split.
        -- right. exact Hf.
        -- split; assumption.

    + destruct (IH g theta k Hin)
        as [n' [m' [Hf [Hg' Hmin]]]].
      exists n', m'.
      split.
      * right. exact Hf.
      * split; assumption.
Qed.

Lemma uev_excl_no_key :
  forall (theta : nnf) (u : list (nnf * nat)),
    NoDup (map fst u) ->
    forall k,
      ~ In (theta, k) (uev_excl theta u).
Proof.
  intros theta u.
  induction u as [|[phi n] us IH];
    intros Hnod k Hin.

  - simpl in Hin.
    contradiction.

  - simpl in Hnod.
    inversion Hnod as [|a l Hnot Htail].
    subst.
    simpl in Hin.

    destruct (nnf_eqdec theta phi) as [Heq | Hneq].

    + subst phi.
      apply Hnot.
      apply in_map_iff.
      exists (theta, k).
      split.
      * reflexivity.
      * exact Hin.

    + destruct Hin as [Hfirst | Hrest].
      * inversion Hfirst; subst.
        contradiction.
      * eapply IH; eauto.
Qed.

Lemma jump_real_child_uev_bound :
  forall (cs : list ptree)
         (fs : full_seqt)
         (xi : nnf)
         (c : ptree)
         (theta : nnf)
         (n : nat),
    proper (tjump cs fs xi) ->
    In c cs ->
    In theta (t_G c) ->
    In (theta, n) (t_uev c) ->
    n <= length (t_H (tjump cs fs xi)).
Proof.
  intros cs fs xi c theta n
    Hp Hc Htheta Huev.

  destruct
    (le_gt_dec n (length (t_H (tjump cs fs xi))))
    as [Hle | Hgt].

  - exact Hle.

  - exfalso.

    assert
      (Hmark : t_mrk (tjump cs fs xi) = true).
    {
      apply
        (proj2
          (proj1
            (@upward_ok (tjump cs fs xi) Hp))).

      unfold jump_should_mark.
      right.

      exists c, theta, n.
      repeat split; assumption.
    }

    rewrite
      (@mrk_all_false (tjump cs fs xi) Hp)
      in Hmark.

    discriminate.
Qed.

Lemma uev_lookup_complete : forall theta n u,
  NoDup (map fst u) -> In (theta,n) u -> uev_lookup theta u = Some n.
Proof.
  intros theta n u. induction u as [|[xi m] u IH]; intros Hnd Hin; [contradiction|].
  inversion Hnd as [|a l Hnot Htail]; subst. simpl.
  destruct Hin as [Heq|Hin].
  - inversion Heq; subst. destruct (nnf_eqdec theta theta); congruence.
  - destruct (nnf_eqdec theta xi) as [->|Hne].
    + exfalso. apply Hnot. change (In (fst (xi,n)) (map fst u)). now apply in_map.
    + now apply IH.
Qed.

Definition uev_lower (theta : nnf) (level : nat) (u : list (nnf * nat)) : Prop :=
  exists n, uev_lookup theta u = Some n /\ level <= n.

Lemma uev_min_lower : forall f g theta level,
  uev_lower theta level f -> uev_lower theta level g ->
  uev_lower theta level (uev_min f g).
Proof.
  induction f as [|[xi n] f IH]; intros g theta level [nf [Hf Hnf]] Hg;
    simpl in Hf; [discriminate|].
  simpl. destruct (nnf_eqdec theta xi) as [Heq|Hne].
  - subst xi. inversion Hf; subst nf. destruct Hg as [ng [Hg Hng]]. rewrite Hg.
    exists (Nat.min n ng). simpl. destruct (nnf_eqdec theta theta); [split; [reflexivity|lia]|contradiction].
  - specialize (IH g theta level (ex_intro _ nf (conj Hf Hnf)) Hg).
    destruct (uev_lookup xi g); [|assumption].
    destruct IH as [m [Hm Hlm]]. exists m. simpl.
    destruct (nnf_eqdec theta xi); [contradiction|auto].
Qed.

Lemma uev_excl_other_lookup : forall u theta xi, theta <> xi ->
  uev_lookup theta (uev_excl xi u) = uev_lookup theta u.
Proof.
  induction u as [|[eta n] u IH]; intros theta xi Hne; [reflexivity|].
  simpl. destruct (nnf_eqdec xi eta) as [->|Hxe]; simpl.
  - destruct (nnf_eqdec theta eta); [contradiction|reflexivity].
  - destruct (nnf_eqdec theta eta); [reflexivity|apply IH; assumption].
Qed.

Lemma uev_excl_other_lower : forall u theta xi level,
  theta <> xi -> uev_lower theta level u ->
  uev_lower theta level (uev_excl xi u).
Proof.
  intros u theta xi level Hne [n [Hn Hlevel]]. exists n.
  rewrite uev_excl_other_lookup; auto.
Qed.

Lemma beta_fulfil_uev_other_lower : forall u theta xi level,
  theta <> xi -> uev_lower theta level u ->
  uev_lower theta level (beta_fulfil_uev xi u).
Proof.
  intros u theta xi level Hne Hlower. destruct xi; simpl; try exact Hlower;
    now apply uev_excl_other_lower.
Qed.

Lemma option_max_lower_left : forall a b n,
  a = Some n -> exists k, option_max a b = Some k /\ n <= k.
Proof. intros a b n ->. destruct b; simpl; eexists; split; [reflexivity|lia|reflexivity|lia]. Qed.
Lemma option_max_lower_right : forall a b n,
  b = Some n -> exists k, option_max a b = Some k /\ n <= k.
Proof. intros a b n ->. destruct a; simpl; eexists; split; [reflexivity|lia|reflexivity|lia]. Qed.

Lemma real_children_max_lower_bound : forall cs c theta n,
  In c cs -> uev_lookup theta (t_uev c) = Some n ->
  exists k, real_children_max theta cs = Some k /\ n <= k.
Proof.
  induction cs as [|d cs IH]; intros c theta n Hc Hu; [contradiction|].
  simpl. destruct Hc as [<-|Hc].
  - eapply option_max_lower_left; eauto.
  - destruct (IH c theta n Hc Hu) as [k [Hk Hnk]].
    destruct (option_max_lower_right (uev_lookup theta (t_uev d)) Hk) as [m [Hm Hkm]].
    exists m. split; [assumption|lia].
Qed.

Lemma blocked_children_max_lower_bound : forall blocked h,
  In h blocked -> exists k, blocked_children_max blocked = Some k /\ snd h <= k.
Proof.
  induction blocked as [|[G n] blocked IH]; intros h Hin; [contradiction|].
  simpl. destruct Hin as [<-|Hin].
  - exact (@option_max_lower_left (Some n) (blocked_children_max blocked) n eq_refl).
  - destruct (IH h Hin) as [k [Hk Hhk]].
    destruct (option_max_lower_right (Some n) Hk) as [m [Hm Hkm]].
    exists m. split; [assumption|lia].
Qed.

Lemma jump_au_value_blocked_lower_bound : forall cs blocked theta h,
  In h blocked -> exists k, jump_au_value cs blocked theta = Some k /\ snd h <= k.
Proof.
  intros cs blocked theta h Hin.
  destruct (@blocked_children_max_lower_bound blocked h Hin) as [n [Hn Hhn]].
  destruct (option_max_lower_right (real_children_max theta cs) Hn) as [k [Hk Hnk]].
  exists k. split; [assumption|lia].
Qed.

Lemma build_jump_au_contains : forall Delta cs blocked phi psi n,
  In (aunt phi psi) Delta -> jump_au_value cs blocked (aunt phi psi) = Some n ->
  In (aunt phi psi,n) (build_jump_au cs blocked Delta).
Proof.
  induction Delta as [|theta Delta IH]; intros cs blocked phi psi n Hin Hv;
    [contradiction|]. cbn [build_jump_au].
  destruct Hin as [Heq|Hin].
  - subst theta. cbn [nnf_isau]. rewrite Hv. now left.
  - specialize (IH cs blocked phi psi n Hin Hv).
    destruct (nnf_isau theta); [destruct (jump_au_value cs blocked theta)|]; simpl; tauto.
Qed.

Lemma proper_jump_au_lower : forall cs fs xi phi psi level,
  proper (tjump cs fs xi) -> In (anext (aunt phi psi)) (s_G (fst fs)) ->
  (exists n, jump_au_value cs
    (get_blocked_jump (fst fs) (temporary_jump_child (fst fs))) (aunt phi psi) = Some n /\ level <= n) ->
  uev_lower (aunt phi psi) level (t_uev (tjump cs fs xi)).
Proof.
  intros cs fs xi phi psi level Hp HG [n [Hv Hn]]. exists n. split; [|assumption].
  apply uev_lookup_complete; [exact (proper_uev_keys Hp)|].
  apply (proj2 (proj2 (upward_ok Hp))). unfold t_uev_jump.
  apply in_or_app. right. apply build_jump_au_contains; [now apply in_anext_in_unanext|exact Hv].
Qed.

Lemma proper_jump_au_virtual_uev_lower_bound : forall cs fs xi Hx y phi psi,
  virtual_step (x := tjump cs fs xi) Hx y ->
  In (anext (aunt phi psi)) (t_G (tjump cs fs xi)) ->
  uev_lower (aunt phi psi) (length (t_H y)) (t_uev (tjump cs fs xi)).
Proof.
  intros cs fs xi Hx y phi psi [c [Hc Hv]] HG.
  pose proof (l_desceq_proper gpt Hx) as Hp.
  pose proof (@virtual_target_opt_sound (tjump cs fs xi) Hx c y Hv) as [_ [h [Hh [Heq [_ [_ [_ [_ Hlen]]]]]]]].
  apply proper_jump_au_lower; try assumption.
  destruct (@jump_au_value_blocked_lower_bound cs
    (get_blocked_jump (fst fs) (temporary_jump_child (fst fs))) (aunt phi psi) h)
    as [n [Hn Hhn]].
  - eapply get_blocked_jump_contains; [exact (pfdownseqt Hp)|exact Hc|exact Hh|exact Heq].
  - exists n. split; [assumption|rewrite Hlen; assumption].
Qed.

(** AU fulfilment. The minimum is taken over recurring core nodes whose Gamma
    contains this eventuality. No closure of a subtree under virtual edges is assumed. *)

Lemma au_next_step : forall u v phi psi,
  psgu u v -> t_isjump (u_node u) ->
  In (anext (aunt phi psi)) (t_G (u_node u)) ->
  In (aunt phi psi) (t_G (u_node v)).
Proof.
  intros u v phi psi Hstep Hj Hnext.
  destruct (sgu_jump Hstep Hj) as [Hch|Hv].
  - eapply temporary_child_anext; [|exact Hnext].
    eapply real_jump_candidate; eauto. apply (l_desceq_proper gpt), u_in_root.
  - destruct (virtual_step_Gamma Hv) as [c [Hc Heq]].
    apply (proj2 Heq). eapply temporary_child_anext; eauto.
Qed.

Lemma recurring_in_root : forall r x, recurring r x -> x <=/ l_root Tl.
Proof. intros r x Hr. destruct (Hr 0) as [n [_ <-]]. apply u_in_root. Qed.

Lemma recurring_proper : forall r x, recurring r x -> proper x.
Proof. intros r x Hr. apply (l_desceq_proper gpt). eapply recurring_in_root; eauto. Qed.

Lemma recurring_unary_child : forall r x c, valid_run r -> recurring r x ->
  ~ t_isjump x -> (forall y, is_child y x -> y = c) -> recurring r c.
Proof.
  intros r x c Hr Hx Hnj Hsingle N. destruct (Hx N) as [i [Hi Hix]].
  exists (S i). split; [lia|]. apply Hsingle.
  pose proof (sgu_nonjump (Hr i)) as Hch. rewrite Hix in Hch. now apply Hch.
Qed.

Lemma minimum_history_recurring_core : forall r P,
  (exists x, recurring r x /\ core_node x (l_root Tl) /\ P x) ->
  exists x, recurring r x /\ core_node x (l_root Tl) /\ P x /\
    forall y, recurring r y -> core_node y (l_root Tl) -> P y ->
      length (t_H x) <= length (t_H y).
Proof.
  intros r P [x [Hx [Hcx HPx]]].
  destruct (least_nat_witness (fun n => exists y,
    recurring r y /\ core_node y (l_root Tl) /\ P y /\ length (t_H y) = n))
    as [n [[y [Hy [Hcy [HPy Hlen]]]] Hmin]].
  - exists (length (t_H x)), x. auto.
  - exists y. repeat split; try assumption.
    intros z Hz Hcz HPz. rewrite Hlen. apply Hmin. exists z. auto.
Qed.

Lemma au_recurring_uev_lower_bound : forall r phi psi level,
  valid_run r ->
  (forall x, recurring r x -> until_pending true phi psi (t_G x)) ->
  (forall x, recurring r x -> ~ In psi (t_G x)) ->
  (forall x, recurring r x -> core_node x (l_root Tl) ->
    In (aunt phi psi) (t_G x) -> level <= length (t_H x)) ->
  forall x, recurring r x -> uev_lower (aunt phi psi) level (t_uev x).
Proof.
  intros r phi psi level Hr HP Hno Hlevel.
  refine (desc_ptree_induction (P := fun x => recurring r x ->
    uev_lower (aunt phi psi) level (t_uev x)) _). intros x IH Hx.
  pose proof (recurring_proper Hx) as Hp.
  pose proof (upward_ok Hp) as Hu.
  destruct x as [c fs xi|c bt fs xi|c bt fs xi|c1 c2 bt fs xi|cs fs xi].
  - simpl in Hu. rewrite (proj1 Hu). apply IH; [now left|].
    eapply recurring_unary_child; eauto; simpl; tauto.
  - assert (Hc : recurring r c) by
      (eapply recurring_unary_child; eauto; simpl; tauto).
    assert (Hneq : aunt phi psi <> xi).
    { intro Heq. subst xi. apply (Hno c Hc).
      pose proof (downward_ok Hp) as Hd. unfold t_G. rewrite Hd.
      cbn [beta1_child s_G nnf_beta1]. now left. }
    simpl in Hu. rewrite Hu. apply beta_fulfil_uev_other_lower; [exact Hneq|].
    apply IH; [now left|exact Hc].
  - simpl in Hu. rewrite Hu. apply IH; [now left|].
    eapply recurring_unary_child; eauto; simpl; tauto.
  - destruct (infinite_alt_fairness Hr Hx) as [H1 H2].
    assert (L1 : uev_lower (aunt phi psi) level (t_uev c1)) by
      (apply IH; [left; now left|assumption]).
    assert (L2 : uev_lower (aunt phi psi) level (t_uev c2)) by
      (apply IH; [left; now right|assumption]).
    assert (Hneq : aunt phi psi <> xi).
    { intro Heq. subst xi. apply (Hno c1 H1).
      pose proof (proj1 (downward_ok Hp)) as Hd. unfold t_G. rewrite Hd. cbn [beta1_child s_G nnf_beta1]. now left. }
    assert (L1ex : uev_lower (aunt phi psi) level (uev_excl xi (t_uev c1)))
      by (now apply uev_excl_other_lower).
    destruct bt; simpl in Hu; rewrite Hu; now apply uev_min_lower.
  - assert (Hnext : In (anext (aunt phi psi)) (t_G (tjump cs fs xi))).
    { apply (pending_jump_next (b := true) (phi := phi) (psi := psi));
      [exact Hp|exact I|now apply HP]. }
    destruct (recurring_successor Hx) as [y [Hy Hedge]].
    destruct (Hedge 0) as [i [_ [Hix Hiy]]].
    pose proof (Hr i) as Hstep.
    assert (Hjump : t_isjump (u_node (r i))) by (rewrite Hix; exact I).
    assert (HGy : In (aunt phi psi) (t_G y)).
    { rewrite <- Hiy. eapply au_next_step; eauto. now rewrite Hix. }
    assert (Hcy : core_node y (l_root Tl)).
    { rewrite <- Hiy. eapply jump_step_core; eauto. }
    destruct (sgu_jump Hstep Hjump) as [Hch|Hv].
    + rewrite Hix, Hiy in Hch.
      assert (Hdesc : y </ tjump cs fs xi) by (now left).
      destruct (IH y Hdesc Hy) as [n [Hn Hln]].
      apply proper_jump_au_lower; try assumption.
      destruct (@real_children_max_lower_bound cs y (aunt phi psi) n Hch Hn) as [m [Hm Hnm]].
      destruct (@option_max_lower_left (real_children_max (aunt phi psi) cs)
        (blocked_children_max (get_blocked_jump (fst fs) (temporary_jump_child (fst fs)))) m Hm)
        as [k [Hk Hmk]].
      exists k. split; [exact Hk|lia].
    + assert (Hv' : virtual_step (x := tjump cs fs xi)
        (recurring_in_root Hx) y).
      { destruct Hv as [c [Hc Hv]]. exists c. split.
        - now rewrite <- Hix.
        - subst y. destruct (r i) as [trail node Hroot]. simpl in *.
          subst node. replace (recurring_in_root Hx) with Hroot by apply proof_irrelevance. exact Hv. }
      destruct (@proper_jump_au_virtual_uev_lower_bound cs fs xi (recurring_in_root Hx) y phi psi Hv' Hnext) as [n [Hn Hln]].
      exists n. split; [assumption|]. specialize (Hlevel y Hy Hcy HGy). lia.
Qed.

Theorem au_fulfilment : forall r, valid_run r -> forall i phi psi,
  In (aunt phi psi) (t_G (u_node (r i))) ->
  exists k, i <= k /\ In psi (t_G (u_node (r k))).
Proof.
  intros r Hr i phi psi Hi.
  apply NNPP. intro Hfail.
  assert (Hno : forall j, i <= j -> ~ In psi (t_G (u_node (r j)))).
  { intros j Hj Hpsi. apply Hfail. now exists j. }
  assert (HP : forall x, recurring r x -> until_pending true phi psi (t_G x)).
  { intros x Hx. destruct (Hx i) as [j [Hj <-]].
    eapply au_unfulfilled_gamma_persistence; eauto. }
  assert (HN : forall x, recurring r x -> ~ In psi (t_G x)).
  { intros x Hx. destruct (Hx i) as [j [Hj <-]]. now apply Hno. }
  assert (Hex : exists x, recurring r x /\ core_node x (l_root Tl) /\ In (aunt phi psi) (t_G x)).
  { destruct (eventually_only_recurring r) as [N HNrec].
    destruct (run_eventually_jump Hr N) as [j [Hj Hjump]].
    exists (u_node (r (S j))). repeat split.
    - apply HNrec. lia.
    - eapply jump_step_core; eauto.
    - eapply au_next_step; eauto.
      apply (pending_jump_next (b := true) (phi := phi) (psi := psi));
        eauto using run_node_proper. }
  destruct (@minimum_history_recurring_core r (fun x => In (aunt phi psi) (t_G x)) Hex) as [x [Hx [Hcx [HGx Hmin]]]].
  destruct (@au_recurring_uev_lower_bound r phi psi (length (t_H x)) Hr HP HN Hmin x Hx) as [n [Hn Hln]].
  destruct Hcx as [p [HpRoot [Hjump Hchild]]].
  pose proof (l_desceq_proper gpt HpRoot) as Hp.
  pose proof (@jump_child_history_shape p x Hp Hjump Hchild) as Hshape.
  destruct p as [c fs xi|c bt fs xi|c bt fs xi|c1 c2 bt fs xi|cs fs xi];
    try contradiction.
  pose proof (@jump_real_child_uev_bound cs fs xi x (aunt phi psi) n Hp Hchild HGx (@uev_lookup_sound (aunt phi psi) (t_uev x) n Hn)) as Hupper.
  rewrite Hshape in Hln. simpl in Hln. lia.
Qed.

(** A designated EX successor for an EU eventuality. *)
Definition eu_candidate (theta : nnf) (s : doseqt) : doseqt :=
  {| s_G := theta :: unanext (s_G s);
     s_H := (theta :: unanext (s_G s), S (length (s_H s))) :: s_H s;
     s_R := s_R s |}.

Definition real_jump_children (x : ptree) : list ptree :=
  match x with tjump cs _ _ => cs | _ => [] end.

Definition eu_target (theta : nnf) (u : uconfig) : option ptree :=
  let x := u_node u in
  let c := eu_candidate theta (t_dose x) in
  match blocked_candidate_dec x c with
  | left Hb => Some (virtual_target_of (u_in_root u) Hb)
  | right _ => find_real_jump_child (s_G c) (real_jump_children x)
  end.

Lemma eu_candidate_in : forall theta s,
  In (enext theta) (s_G s) -> In (eu_candidate theta s) (temporary_jump_child s).
Proof.
  intros theta s H. apply in_enext_in_unenext in H.
  unfold temporary_jump_child. destruct (unenext (s_G s)) as [|a l] eqn:Heq;
    [contradiction|]. apply in_map_iff. exists theta. split; [reflexivity|exact H].
Qed.

Lemma find_real_jump_child_sound : forall cs D y,
  find_real_jump_child D cs = Some y -> In y cs /\ eqset (t_G y) D.
Proof.
  induction cs as [|c cs IH]; intros D y H; [discriminate|].
  simpl in H. destruct (eqset_dec nnf_eqdec (t_G c) D) as [Heq|Hne].
  - inversion H; subst. split; [now left|assumption].
  - destruct (IH D y H) as [Hy HE]. split; [now right|assumption].
Qed.

Lemma find_real_jump_child_exists : forall cs D,
  (exists c, In c cs /\ eqset (t_G c) D) ->
  exists y, find_real_jump_child D cs = Some y.
Proof.
  induction cs as [|c cs IH]; intros D [y [Hy HE]]; [contradiction|].
  simpl. destruct (eqset_dec nnf_eqdec (t_G c) D) as [Heq|Hne].
  - now exists c.
  - apply IH. destruct Hy as [<-|Hy]; [contradiction|]. now exists y.
Qed.

Lemma get_blocked_jump_in_history : forall s candidates h,
  In h (get_blocked_jump s candidates) -> In h (s_H s).
Proof.
  intros s candidates. induction candidates as [|c cs IH]; intros h H; [contradiction|].
  simpl in H. destruct (get_blocker_G (s_G c) s) as [[h' [Hh' HEh]]|Hnone].
  - destruct H as [<-|H]; [assumption|now apply IH].
  - now apply IH.
Qed.

Lemma blocked_lookup_sound : forall blocked D n,
  blocked_lookup D blocked = Some n ->
  exists G, In (G,n) blocked /\ eqset G D.
Proof.
  induction blocked as [|[G m] blocked IH]; intros D n H; [discriminate|].
  simpl in H. destruct (eqset_dec nnf_eqdec G D) as [HE|Hne].
  - inversion H; subst. exists G. split; [now left|assumption].
  - destruct (IH D n H) as [G' [Hin HE]]. exists G'. split; [now right|assumption].
Qed.

Lemma blocked_lookup_exists : forall blocked D h,
  In h blocked -> eqset (fst h) D -> exists n, blocked_lookup D blocked = Some n.
Proof.
  induction blocked as [|[G m] blocked IH]; intros D h Hin HE; [contradiction|].
  simpl. destruct (eqset_dec nnf_eqdec G D) as [Heq|Hne].
  - now exists m.
  - apply (IH D h); [|assumption]. destruct Hin as [<-|Hin]; [contradiction|assumption].
Qed.

Lemma blocked_lookup_aligned : forall s candidates D h,
  regular s -> In h (get_blocked_jump s candidates) -> eqset (fst h) D ->
  blocked_lookup D (get_blocked_jump s candidates) = Some (snd h).
Proof.
  intros s candidates D h Hreg Hh HE.
  destruct (@blocked_lookup_exists (get_blocked_jump s candidates) D h Hh HE) as [n Hn].
  destruct (@blocked_lookup_sound (get_blocked_jump s candidates) D n Hn) as [G [HG HEG]].
  assert (h = (G,n)).
  { eapply history_matching_unique; eauto using nodup_H, get_blocked_jump_in_history. }
  subst h. exact Hn.
Qed.

Lemma blocked_lookup_unblocked : forall s candidates D,
  not_blocked_Gamma D s -> blocked_lookup D (get_blocked_jump s candidates) = None.
Proof.
  intros s candidates D Hnone.
  destruct (blocked_lookup D (get_blocked_jump s candidates)) as [n|] eqn:Hn;
    [|reflexivity]. exfalso.
  destruct (@blocked_lookup_sound (get_blocked_jump s candidates) D n Hn) as [G [HG HE]].
  apply Hnone. apply InA_alt. exists G. split; [now apply eqset_sym|].
  change (In (fst (G,n)) (map fst (s_H s))). apply in_map.
  eapply get_blocked_jump_in_history; eauto.
Qed.

Lemma eu_target_in_next_nodes : forall theta u y,
  eu_target theta u = Some y -> In y (next_nodes u).
Proof.
  intros theta u y H. unfold eu_target in H.
  destruct (blocked_candidate_dec (u_node u) (eu_candidate theta (t_dose (u_node u))))
    as [Hb|Hnb].
  - inversion H; subst y. pose proof (proj1 Hb) as Hj.
    destruct u as [trail x Hx]. destruct x; try contradiction.
    unfold next_nodes. apply jump_next_nodes_spec; [exact I|]. right.
    exists (eu_candidate theta (t_dose (tjump l f n))). split.
    + exact (proj1 (proj2 Hb)).
    + apply virtual_target_opt_blocked.
  - destruct u as [trail x Hx]. destruct x; try discriminate.
    apply find_real_jump_child_sound in H. unfold next_nodes.
    apply jump_next_nodes_spec; [exact I|]. left. exact (proj1 H).
Qed.

Lemma eu_target_spec : forall theta u,
  t_isjump (u_node u) -> In (enext theta) (t_G (u_node u)) ->
  exists y, eu_target theta u = Some y /\
    eqset (t_G y) (theta :: unanext (t_G (u_node u))) /\
    ((is_child y (u_node u) /\
       jump_succ_value (t_dose (u_node u)) (real_jump_children (u_node u))
         (get_blocked_jump (t_dose (u_node u)) (temporary_jump_child (t_dose (u_node u))))
         theta theta = uev_lookup theta (t_uev y)) \/
     (virtual_step (u_in_root u) y /\
       jump_succ_value (t_dose (u_node u)) (real_jump_children (u_node u))
         (get_blocked_jump (t_dose (u_node u)) (temporary_jump_child (t_dose (u_node u))))
         theta theta = Some (length (t_H y)))).
Proof.
  intros theta u Hj Hnext.
  pose proof (l_desceq_proper gpt (u_in_root u)) as Hp.
  pose proof (@eu_candidate_in theta (t_dose (u_node u)) Hnext) as Hcandidate.
  unfold eu_target.
  destruct (blocked_candidate_dec (u_node u) (eu_candidate theta (t_dose (u_node u))))
    as [Hb|Hnb].
  - set (y := virtual_target_of (u_in_root u) Hb).
    exists y. split; [reflexivity|].
    pose proof (virtual_target_of_spec (u_in_root u) Hb) as Hloop.
    destruct Hloop as [h [Hh [HE [_ [_ [_ [HG Hlevel]]]]]]].
    split.
    + eapply eqset_tran; [exact HG|exact HE].
    + right. split.
      * exists (eu_candidate theta (t_dose (u_node u))). split; [exact Hcandidate|].
        apply virtual_target_opt_blocked.
      * unfold jump_succ_value. cbv zeta.
        assert (Hin : In h (get_blocked_jump (t_dose (u_node u))
          (temporary_jump_child (t_dose (u_node u))))).
        { eapply get_blocked_jump_contains; [exact (pfdownseqt Hp)|exact Hcandidate|exact Hh|exact HE]. }
        rewrite (@blocked_lookup_aligned (t_dose (u_node u))
          (temporary_jump_child (t_dose (u_node u)))
          (theta :: unanext (s_G (t_dose (u_node u)))) h (pfdownseqt Hp) Hin HE).
        f_equal. symmetry. exact Hlevel.
  - assert (Hnone : not_blocked_Gamma (theta :: unanext (t_G (u_node u))) (t_dose (u_node u))).
    { intro Hbad. apply Hnb. repeat split; try assumption.
      apply InA_alt in Hbad. destruct Hbad as [G [HE HG]].
      apply in_map_iff in HG. destruct HG as [h [Hfst Hh]].
      exists h. split; [assumption|]. rewrite Hfst. now apply eqset_sym. }
    destruct (unblocked_candidate_real_child (u_in_root u) Hj Hcandidate Hnb) as [c [Hch Hc]].
    assert (Hex : exists y, find_real_jump_child
      (theta :: unanext (t_G (u_node u))) (real_jump_children (u_node u)) = Some y).
    { apply find_real_jump_child_exists. exists c. split.
      - destruct (u_node u); try contradiction. exact Hch.
      - unfold t_G. rewrite Hc. apply eqset_refl. }
    destruct Hex as [y Hy]. exists y. split; [exact Hy|].
    destruct (@find_real_jump_child_sound (real_jump_children (u_node u)) _ y Hy) as [Hiny HE].
    split; [exact HE|]. left. split.
    + destruct (u_node u); try contradiction. exact Hiny.
    + unfold jump_succ_value. cbv zeta. rewrite (@blocked_lookup_unblocked (t_dose (u_node u))
        (temporary_jump_child (t_dose (u_node u)))
        (theta :: unanext (s_G (t_dose (u_node u)))) Hnone).
      unfold t_G in Hy. now rewrite Hy.
Qed.

Definition choose_node (u : uconfig) (y : ptree) : uconfig :=
  match find (fun v => if ptree_eqdec (u_node v) y then true else false) (futr_list u) with
  | Some v => v
  | None => choose_futr_at u 0
  end.

Lemma choose_node_valid : forall u y, psgu u (choose_node u y).
Proof.
  intros u y. unfold choose_node.
  destruct (find (fun v => if ptree_eqdec (u_node v) y then true else false) (futr_list u))
    as [v|] eqn:Hfind; [|apply choose_futr_at_spec].
  apply find_some in Hfind. apply futr_list_spec. exact (proj1 Hfind).
Qed.

Lemma choose_node_matches : forall u y, In y (next_nodes u) -> u_node (choose_node u y) = y.
Proof.
  intros u y Hin. unfold choose_node.
  destruct (find (fun v => if ptree_eqdec (u_node v) y then true else false) (futr_list u))
    as [v|] eqn:Hfind.
  - apply find_some in Hfind. destruct Hfind as [_ Htest].
    destruct (ptree_eqdec (u_node v) y); [assumption|discriminate].
  - assert (Hv : exists v, In v (futr_list u) /\ u_node v = y).
    { unfold futr_list. exists {| u_trail := u_trail u ++ [u_node u];
        u_node := y; u_in_root := next_node_in_root u y Hin |}.
      split; [apply map_in_In_iff; now exists y, Hin|reflexivity]. }
    destruct Hv as [v [Hv Heq]]. apply find_none with (x := v) in Hfind; [|assumption].
    rewrite Heq in Hfind. destruct (ptree_eqdec y y); [discriminate|contradiction].
Qed.

Definition eu_choose (theta : nnf) (u : uconfig) : uconfig :=
  match eu_target theta u with
  | Some y => choose_node u y
  | None => choose_futr_at u 0
  end.

Lemma eu_choose_valid : forall theta u, psgu u (eu_choose theta u).
Proof.
  intros theta u. unfold eu_choose. destruct (eu_target theta u);
    auto using choose_node_valid, choose_futr_at_spec.
Qed.

Lemma eu_choose_target : forall theta u y,
  eu_target theta u = Some y -> u_node (eu_choose theta u) = y.
Proof.
  intros theta u y Hy. unfold eu_choose. rewrite Hy.
  apply choose_node_matches. eapply eu_target_in_next_nodes; eauto.
Qed.

Fixpoint eu_run (theta : nnf) (u : uconfig) (n : nat) : uconfig :=
  match n with 0 => u | S k => eu_choose theta (eu_run theta u k) end.

Lemma eu_run_valid : forall theta u, run_from u (eu_run theta u).
Proof. intros theta u. split; [reflexivity|]. intro n. apply eu_choose_valid. Qed.

Lemma eu_choose_enumerated : forall theta u,
  exists k, choose_futr_at u k = eu_choose theta u.
Proof. intros. apply choose_futr_at_complete, eu_choose_valid. Qed.

(** EU fulfilment along the designated EX strategy. *)

Definition eu_selected (theta : nnf) (r : urun) : Prop :=
  forall n, r (S n) = eu_choose theta (r n).

Lemma eu_run_selected : forall theta u, eu_selected theta (eu_run theta u).
Proof. intros theta u n. reflexivity. Qed.

Lemma eu_chosen_next : forall theta u,
  t_isjump (u_node u) -> In (enext theta) (t_G (u_node u)) ->
  In theta (t_G (u_node (eu_choose theta u))).
Proof.
  intros theta u Hj Hnext.
  destruct (eu_target_spec theta u Hj Hnext) as [y [Hy [HE _]]].
  rewrite (eu_choose_target theta u Hy). apply (proj2 HE). now left.
Qed.

Lemma eu_pending_step : forall phi psi u,
  until_pending false phi psi (t_G (u_node u)) ->
  ~ In psi (t_G (u_node (eu_choose (eunt phi psi) u))) ->
  until_pending false phi psi (t_G (u_node (eu_choose (eunt phi psi) u))).
Proof.
  intros phi psi u HP Hno. pose proof (l_desceq_proper gpt (u_in_root u)) as Hp.
  destruct (t_isstate_dec (u_node u)) as [Hj|Hj].
  - left. apply eu_chosen_next; [assumption|].
    exact (pending_jump_next Hp Hj HP).
  - eapply pending_nonjump_child; [exact Hp|exact Hj| |exact HP|exact Hno].
    apply (sgu_nonjump (eu_choose_valid (eunt phi psi) u) Hj).
Qed.

Lemma eu_unfulfilled_gamma_persistence : forall r phi psi,
  eu_selected (eunt phi psi) r -> forall i,
  In (eunt phi psi) (t_G (u_node (r i))) ->
  (forall j, i <= j -> ~ In psi (t_G (u_node (r j)))) ->
  forall j, i <= j -> until_pending false phi psi (t_G (u_node (r j))).
Proof.
  intros r phi psi Hsel i Hi Hno. apply induction_from_rank.
  - now left.
  - intros j Hj HP. rewrite Hsel. apply eu_pending_step; [assumption|].
    rewrite <- Hsel. apply Hno. lia.
Qed.

Lemma eu_unfulfilled_state_enext : forall r phi psi,
  eu_selected (eunt phi psi) r -> forall i,
  In (eunt phi psi) (t_G (u_node (r i))) ->
  (forall j, i <= j -> ~ In psi (t_G (u_node (r j)))) ->
  forall j, i <= j -> t_isjump (u_node (r j)) ->
  In (enext (eunt phi psi)) (t_G (u_node (r j))).
Proof.
  intros r phi psi Hsel i Hi Hno j Hij Hj.
  apply (pending_jump_next (b := false) (phi := phi) (psi := psi));
    eauto using run_node_proper, eu_unfulfilled_gamma_persistence.
Qed.

Lemma build_jump_eu_contains : forall phis s cs blocked phi psi n,
  In (eunt phi psi) phis -> jump_succ_value s cs blocked (eunt phi psi) (eunt phi psi) = Some n ->
  In (eunt phi psi,n) (build_jump_eu s cs blocked phis).
Proof.
  induction phis as [|theta phis IH]; intros s cs blocked phi psi n Hin Hv;
    [contradiction|]. cbn [build_jump_eu]. destruct Hin as [Heq|Hin].
  - subst theta. cbn [nnf_iseu]. rewrite Hv. now left.
  - specialize (IH s cs blocked phi psi n Hin Hv).
    destruct (nnf_iseu theta); [destruct (jump_succ_value s cs blocked theta theta)|]; simpl; tauto.
Qed.

Lemma proper_jump_eu_lower : forall x phi psi level,
  proper x -> t_isjump x -> In (enext (eunt phi psi)) (t_G x) ->
  (exists n, jump_succ_value (t_dose x) (real_jump_children x)
    (get_blocked_jump (t_dose x) (temporary_jump_child (t_dose x)))
    (eunt phi psi) (eunt phi psi) = Some n /\ level <= n) ->
  uev_lower (eunt phi psi) level (t_uev x).
Proof.
  intros x phi psi level Hp Hj HG [n [Hv Hn]].
  destruct x as [c fs xi|c bt fs xi|c bt fs xi|c1 c2 bt fs xi|cs fs xi];
    try contradiction.
  exists n. split; [|assumption].
  apply uev_lookup_complete; [exact (proper_uev_keys Hp)|].
  apply (proj2 (proj2 (upward_ok Hp))). unfold t_uev_jump.
  apply in_or_app. left. apply build_jump_eu_contains; [now apply in_enext_in_unenext|exact Hv].
Qed.

Lemma eu_recurring_uev_lower_bound : forall r phi psi level,
  valid_run r -> eu_selected (eunt phi psi) r ->
  (forall x, recurring r x -> until_pending false phi psi (t_G x)) ->
  (forall x, recurring r x -> ~ In psi (t_G x)) ->
  (forall x, recurring r x -> core_node x (l_root Tl) ->
    In (eunt phi psi) (t_G x) -> level <= length (t_H x)) ->
  forall x, recurring r x -> uev_lower (eunt phi psi) level (t_uev x).
Proof.
  intros r phi psi level Hr Hsel HP Hno Hlevel.
  refine (desc_ptree_induction (P := fun x => recurring r x ->
    uev_lower (eunt phi psi) level (t_uev x)) _). intros x IH Hx.
  pose proof (recurring_proper Hx) as Hp.
  pose proof (upward_ok Hp) as Hu.
  destruct x as [c fs xi|c bt fs xi|c bt fs xi|c1 c2 bt fs xi|cs fs xi].
  - simpl in Hu. rewrite (proj1 Hu). apply IH; [now left|].
    eapply recurring_unary_child; eauto; simpl; tauto.
  - assert (Hc : recurring r c) by
      (eapply recurring_unary_child; eauto; simpl; tauto).
    assert (Hneq : eunt phi psi <> xi).
    { intro Heq. subst xi. apply (Hno c Hc).
      pose proof (downward_ok Hp) as Hd. unfold t_G. rewrite Hd.
      cbn [beta1_child s_G nnf_beta1]. now left. }
    simpl in Hu. rewrite Hu. apply beta_fulfil_uev_other_lower; [exact Hneq|].
    apply IH; [now left|exact Hc].
  - simpl in Hu. rewrite Hu. apply IH; [now left|].
    eapply recurring_unary_child; eauto; simpl; tauto.
  - destruct (infinite_alt_fairness Hr Hx) as [H1 H2].
    assert (L1 : uev_lower (eunt phi psi) level (t_uev c1)) by
      (apply IH; [left; now left|assumption]).
    assert (L2 : uev_lower (eunt phi psi) level (t_uev c2)) by
      (apply IH; [left; now right|assumption]).
    assert (Hneq : eunt phi psi <> xi).
    { intro Heq. subst xi. apply (Hno c1 H1).
      pose proof (proj1 (downward_ok Hp)) as Hd. unfold t_G. rewrite Hd.
      cbn [beta1_child s_G nnf_beta1]. now left. }
    assert (L1ex : uev_lower (eunt phi psi) level (uev_excl xi (t_uev c1)))
      by (now apply uev_excl_other_lower).
    destruct bt; simpl in Hu; rewrite Hu; now apply uev_min_lower.
  - destruct (recurring_successor Hx) as [y [Hy Hedge]].
    destruct (Hedge 0) as [i [_ [Hix Hiy]]].
    assert (Hjump : t_isjump (u_node (r i))) by (rewrite Hix; exact I).
    assert (Hnext : In (enext (eunt phi psi)) (t_G (u_node (r i)))).
    { apply (pending_jump_next (b := false) (phi := phi) (psi := psi));
        [apply run_node_proper|exact Hjump|rewrite Hix; now apply HP]. }
    destruct (eu_target_spec (eunt phi psi) (r i) Hjump Hnext) as [z [Hz [HE Hvalue]]].
    assert (Hzy : z = y).
    { rewrite (Hsel i) in Hiy. rewrite (eu_choose_target (eunt phi psi) (r i) Hz) in Hiy. exact Hiy. }
    subst z.
    assert (HGy : In (eunt phi psi) (t_G y)) by (apply (proj2 HE); now left).
    assert (Hcy : core_node y (l_root Tl)).
    { rewrite <- Hiy. eapply jump_step_core; eauto. }
    rewrite <- Hix. apply proper_jump_eu_lower;
      [apply run_node_proper|exact Hjump|exact Hnext|].
    destruct Hvalue as [[Hch Hvalue]|[Hv Hvalue]].
    + assert (Hdesc : y </ tjump cs fs xi) by (left; now rewrite <- Hix).
      destruct (IH y Hdesc Hy) as [n [Hn Hln]]. rewrite Hvalue. now exists n.
    + exists (length (t_H y)). split; [exact Hvalue|]. now apply Hlevel.
Qed.

Theorem eu_selected_fulfilment : forall r phi psi,
  valid_run r -> eu_selected (eunt phi psi) r -> forall i,
  In (eunt phi psi) (t_G (u_node (r i))) ->
  exists k, i <= k /\ In psi (t_G (u_node (r k))).
Proof.
  intros r phi psi Hr Hsel i Hi.
  apply NNPP. intro Hfail.
  assert (Hno : forall j, i <= j -> ~ In psi (t_G (u_node (r j)))).
  { intros j Hj Hpsi. apply Hfail. now exists j. }
  assert (HP : forall x, recurring r x -> until_pending false phi psi (t_G x)).
  { intros x Hx. destruct (Hx i) as [j [Hj <-]].
    eapply eu_unfulfilled_gamma_persistence; eauto. }
  assert (HN : forall x, recurring r x -> ~ In psi (t_G x)).
  { intros x Hx. destruct (Hx i) as [j [Hj <-]]. now apply Hno. }
  assert (Hex : exists x, recurring r x /\ core_node x (l_root Tl) /\ In (eunt phi psi) (t_G x)).
  { destruct (eventually_only_recurring r) as [N HNrec].
    destruct (run_eventually_jump Hr N) as [j [Hj Hjump]].
    exists (u_node (r (S j))). repeat split.
    - apply HNrec. lia.
    - eapply jump_step_core; eauto.
    - rewrite Hsel. apply eu_chosen_next; [exact Hjump|].
      apply (pending_jump_next (b := false) (phi := phi) (psi := psi));
        eauto using run_node_proper. }
  destruct (@minimum_history_recurring_core r (fun x => In (eunt phi psi) (t_G x)) Hex)
    as [x [Hx [Hcx [HGx Hmin]]]].
  destruct (@eu_recurring_uev_lower_bound r phi psi (length (t_H x)) Hr Hsel HP HN Hmin x Hx)
    as [n [Hn Hln]].
  destruct Hcx as [p [HpRoot [Hjump Hchild]]].
  pose proof (l_desceq_proper gpt HpRoot) as Hp.
  pose proof (@jump_child_history_shape p x Hp Hjump Hchild) as Hshape.
  destruct p as [c fs xi|c bt fs xi|c bt fs xi|c1 c2 bt fs xi|cs fs xi];
    try contradiction.
  pose proof (@jump_real_child_uev_bound cs fs xi x (eunt phi psi) n Hp Hchild HGx
    (@uev_lookup_sound (eunt phi psi) (t_uev x) n Hn)) as Hupper.
  rewrite Hshape in Hln. simpl in Hln. lia.
Qed.

Theorem eu_fulfilment : forall u phi psi,
  In (eunt phi psi) (t_G (u_node u)) ->
  exists r, run_from u r /\ eu_selected (eunt phi psi) r /\
    exists k, In psi (t_G (u_node (r k))).
Proof.
  intros u phi psi Hi. exists (eu_run (eunt phi psi) u).
  split; [apply eu_run_valid|]. split; [apply eu_run_selected|].
  destruct (@eu_selected_fulfilment (eu_run (eunt phi psi) u) phi psi
    (proj2 (eu_run_valid (eunt phi psi) u)) (eu_run_selected (eunt phi psi) u) 0 Hi)
    as [k [_ Hk]]. now exists k.
Qed.

(** A model transition consists of finitely many propositional expansions and
    one jump. Its label must retain the formulas seen during expansion; the
    jump Gamma alone need not contain a formula already expanded away. *)
Definition nonjump_step (u v : uconfig) : Prop :=
  ~ t_isjump (u_node u) /\ psgu u v.

Definition state_step (u v : uconfig) : Prop :=
  exists s, clos_refl_trans uconfig nonjump_step u s /\
    t_isjump (u_node s) /\ psgu s v.

Lemma run_nonjump_prefix : forall r, valid_run r -> forall i j,
  i <= j -> (forall k, i <= k < j -> ~ t_isjump (u_node (r k))) ->
  clos_refl_trans uconfig nonjump_step (r i) (r j).
Proof.
  intros r Hr i.
  refine (induction_from_rank i (fun j =>
    (forall k, i <= k < j -> ~ t_isjump (u_node (r k))) ->
    clos_refl_trans uconfig nonjump_step (r i) (r j)) _ _).
  - intro H. apply rt_refl.
  - intros j Hij IH Hnone.
    apply rt_trans with (r j).
    + apply IH. intros k Hk. apply Hnone. lia.
    + apply rt_step. split; [apply Hnone; lia|apply Hr].
Qed.

Lemma valid_run_state_step : forall r, valid_run r -> forall i,
  exists j, i <= j /\ state_step (r i) (r (S j)).
Proof.
  intros r Hr i.
  destruct (least_nat_witness (fun j => i <= j /\ t_isjump (u_node (r j))))
    as [j [[Hij Hjump] Hmin]].
  - apply run_eventually_jump. exact Hr.
  - exists j. split; [assumption|]. exists (r j). repeat split; try assumption; try apply Hr.
    apply run_nonjump_prefix; try assumption.
    intros k Hk Hjumpk. assert (j <= k) by (apply Hmin; split; [lia|assumption]). lia.
Qed.

Lemma state_step_target_core : forall u v,
  state_step u v -> core_node (u_node v) (l_root Tl).
Proof.
  intros u v [s [_ [Hjump Hstep]]]. eapply jump_step_core; eauto.
Qed.

Lemma state_step_total : forall u, exists v, state_step u v.
Proof.
  intro u. destruct (run_exists u) as [r [Hstart Hr]].
  destruct (valid_run_state_step Hr 0) as [j [_ Hstep]].
  exists (r (S j)). now rewrite Hstart in Hstep.
Qed.

End Unravelling.
