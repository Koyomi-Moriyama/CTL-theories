Require Import utils nnf closure semantics seqt ptree proper unravel.
From LTLTab Require Import hintikka.
From Stdlib Require Import List ListSet SetoidList Arith Lia Relations String Logic.ChoiceFacts.
Import ListNotations.
Set Implicit Arguments.

(** Rule execution for the current CTL constructors. No legacy loop node or
    numerical Kripke-world assumption is used. *)

Lemma desceq_size_le : forall x y, x <=/ y -> tree_size x <= tree_size y.
Proof.
  intros x y [H| ->]; [pose proof (desc_lt_tree_size H); lia|lia].
Qed.

Lemma core_root_impossible : forall rt, ~ core_node rt rt.
Proof.
  intros rt [p [Hp [_ Hchild]]].
  pose proof (desceq_size_le Hp).
  pose proof (child_lt_tree_size Hchild). lia.
Qed.

(** The existing filler is closed under its own root. Consequently an open
    proof object cannot represent a recursive sequent with inherited history. *)
Lemma filler_root_history_empty : forall rt, filler rt -> t_H rt = [].
Proof.
  intros rt F. destruct (t_H rt) as [|h hs] eqn:HH; [reflexivity|].
  destruct (F rt h (desceq_refl) (ltac:(rewrite HH; now left)))
    as [y [Hry [Hyr [Hcore _]]]].
  assert (rt = y).
  { destruct Hry as [Hry|Hry]; [|assumption].
    pose proof (desc_lt_tree_size Hry). pose proof (desceq_size_le Hyr). lia. }
  subst y. exfalso. exact (core_root_impossible Hcore).
Qed.

Lemma open_info_history_empty : forall s, open_info s -> s_H s = [].
Proof.
  intros s [x [F [_ Hs]]]. rewrite <- Hs. exact (filler_root_history_empty F).
Qed.

Lemma core_node_lift : forall y c x, core_node y c -> c <=/ x -> core_node y x.
Proof.
  intros y c x [p [Hp [Hj Hch]]] Hcx. exists p. repeat split; try assumption.
  eapply desceq_trans; eauto.
Qed.

Definition filler_parent (x : ptree) (Hempty : t_H x = [])
  (Fchildren : forall c, is_child c x -> filler c) : filler x.
Proof.
  intros z h Hz Hh. destruct (ptree_eqdec z x) as [->|Hne].
  - rewrite Hempty in Hh. contradiction.
  - assert (Hdesc : z </ x) by (destruct Hz; congruence).
    destruct (desc_child_or_child_dec Hdesc) as [[c [Hch Hzc]]|Hch].
    + destruct (Fchildren c Hch z h (or_introl Hzc) Hh)
        as [y [Hzy [Hyc [Hcore [HG Hlevel]]]]].
      exists y. split; [exact Hzy|]. split.
      * eapply desceq_trans; [exact Hyc|]. eapply child_desceq; eauto using desceq_refl.
      * split.
        -- eapply core_node_lift; [exact Hcore|]. eapply child_desceq; eauto using desceq_refl.
        -- now split.
    + destruct (Fchildren z Hch z h desceq_refl Hh)
        as [y [Hzy [Hyz [Hcore [HG Hlevel]]]]].
      exists y. split; [exact Hzy|]. split.
      * eapply desceq_trans; [exact Hyz|]. eapply child_desceq; eauto using desceq_refl.
      * split.
        -- eapply core_node_lift; [exact Hcore|]. eapply child_desceq; eauto using desceq_refl.
        -- now split.
Defined.

Lemma gproper_parent : forall x, proper x ->
  (forall c, is_child c x -> gproper c) -> gproper x.
Proof.
  intros x Hp Hchildren. split; [assumption|]. intros y Hy.
  destruct (desc_desceq_child Hy) as [c [Hc Hyc]].
  eapply desceq_proper; [apply Hchildren; exact Hc|exact Hyc].
Qed.

Lemma proper_nonjump_parent : forall x c,
  proper c -> regular (t_dose x) ->
  (forall phi, t_prinform x = Some phi -> In phi (t_G x)) ->
  proper_prinform x -> proper_downward x -> proper_upward x ->
  ~ t_isjump x -> t_H x = t_H c ->
  NoDup (map fst (t_uev x)) -> t_mrk x = false -> proper x.
Proof.
  intros x c Hp Hr Hprin Hkind Hd Hu Hnj HH Hkeys Hmark.
  constructor; try assumption.
  - intro Hj. exfalso. apply Hnj. exact Hj.
  - intros Hj. contradiction.
  - intros G n Hin Hn. rewrite HH in Hin |- *.
    exact (@proper_history_numbering c Hp G n Hin Hn).
  - intros G n Hin. rewrite HH in Hin. exact (@history_numbering_positive c Hp G n Hin).
  - rewrite HH. exact (history_numbering_unique Hp).
Qed.

(** Alpha: copy the entire child up-sequent, including its mark. *)
Definition alpha_open (s : doseqt) (Hr : regular s) phi
  (Ha : nnf_isalpha phi) (Hin : In phi (s_G s))
  (ci : open_info (alpha_child phi s)) : open_info s.
Proof.
  destruct ci as [c [Fc [[Hp Hdp] Hd]]].
  set (x := talpha c (s, t_upse c) phi).
  assert (HH : t_H x = t_H c) by (unfold t_H; rewrite Hd; reflexivity).
  assert (HF : filler x).
  { apply filler_parent.
    - rewrite HH. exact (filler_root_history_empty Fc).
    - intros y Hy. change (y = c) in Hy. now subst y. }
  exists x, HF. split; [|reflexivity].
  apply gproper_parent.
  - apply (@proper_nonjump_parent x c Hp Hr); try assumption.
    + intros psi E. injection E as E. subst psi. exact Hin.
    + split; reflexivity.
    + simpl; tauto.
    + exact (proper_uev_keys Hp).
    + exact (mrk_all_false Hp).
  - intros y Hy. change (y = c) in Hy. subst y. now split.
Defined.

Definition alpha_rule (s : doseqt) (Hr : regular s) phi
  (Ha : nnf_isalpha phi) (Hin : In phi (s_G s))
  (child : status (alpha_child phi s)) : status s :=
  match child with
  | open ci => open (alpha_open Hr Ha Hin ci)
  | closed Hclosed => closed (unsat_alpha_child Ha Hin Hclosed)
  end.

(** Both until rules discharge the principal key on their fulfilment branch. *)
Definition formula_beta_type (phi : nnf) : beta_type :=
  match phi with eunt _ _ => beta_eu | aunt _ _ => beta_au | _ => beta_or end.

Definition beta_child (first : bool) (phi : nnf) (s : doseqt) :=
  if first then beta1_child phi s else beta2_child phi s.

Lemma uev_excl_keys_incl : forall phi u,
  incl (map fst (uev_excl phi u)) (map fst u).
Proof.
  intros phi u. induction u as [|[xi n] u IH]; simpl; [apply incl_refl|].
  destruct (nnf_eqdec phi xi); simpl; intros x Hx.
  - now right.
  - destruct Hx as [Hx|Hx]; [now left|right; now apply IH].
Qed.

Lemma uev_excl_keys_nodup : forall phi u,
  NoDup (map fst u) -> NoDup (map fst (uev_excl phi u)).
Proof.
  intros phi u. induction u as [|[xi n] u IH]; intros Hnd; [exact Hnd|].
  inversion Hnd as [|a l Hnot Htail]; subst. simpl.
  destruct (nnf_eqdec phi xi); [assumption|]. simpl. constructor.
  - intro Hin. apply Hnot. eapply uev_excl_keys_incl; eauto.
  - now apply IH.
Qed.

Lemma beta_fulfil_uev_keys : forall phi u,
  NoDup (map fst u) -> NoDup (map fst (beta_fulfil_uev phi u)).
Proof. intros phi u H. destruct phi; simpl; auto using uev_excl_keys_nodup. Qed.

Definition unary_beta (first : bool) (c : ptree) (s : doseqt) (phi : nnf) :=
  if first then tbeta1 c (formula_beta_type phi)
    (s, {|s_mrk := t_mrk c; s_uev := beta_fulfil_uev phi (t_uev c)|}) phi
  else tbeta2 c (formula_beta_type phi) (s, t_upse c) phi.

Definition beta_single_open (first : bool) (s : doseqt) (Hr : regular s) phi
  (Hb : nnf_isbeta phi) (Hin : In phi (s_G s))
  (ci : open_info (beta_child first phi s)) : open_info s.
Proof.
  destruct ci as [c [Fc [[Hp Hdp] Hd]]].
  set (x := unary_beta first c s phi).
  assert (Hchildren : forall y, is_child y x -> y = c)
    by (intros y Hy; destruct first; exact Hy).
  assert (HH : t_H x = t_H c).
  { unfold t_H. rewrite Hd. destruct first; reflexivity. }
  assert (HF : filler x).
  { apply filler_parent.
    - rewrite HH. exact (filler_root_history_empty Fc).
    - intros y Hy. now rewrite (Hchildren y Hy). }
  exists x, HF. split; [|destruct first; reflexivity].
  apply gproper_parent.
  - apply (@proper_nonjump_parent x c Hp).
    + destruct first; exact Hr.
    + intros psi E. assert (phi = psi) by (destruct first; now injection E).
      subst psi. destruct first; exact Hin.
    + destruct first; exact Hb.
    + destruct first; exact Hd.
    + destruct first; reflexivity.
    + destruct first; simpl; tauto.
    + exact HH.
    + destruct first; [apply beta_fulfil_uev_keys|]; exact (proper_uev_keys Hp).
    + destruct first; exact (mrk_all_false Hp).
  - intros y Hy. rewrite (Hchildren y Hy). now split.
Defined.

Lemma uev_min_keys_incl : forall f g,
  incl (map fst (uev_min f g)) (map fst f).
Proof.
  induction f as [|[xi n] f IH]; intro g; simpl; [apply incl_refl|].
  destruct (uev_lookup xi g); simpl; intros x Hx.
  - destruct Hx as [Hx|Hx]; [now left|right; now apply IH with g].
  - right. now apply IH with g.
Qed.

Lemma uev_min_keys_nodup : forall f g,
  NoDup (map fst f) -> NoDup (map fst (uev_min f g)).
Proof.
  induction f as [|[xi n] f IH]; intros g Hnd; [exact Hnd|].
  inversion Hnd as [|a l Hnot Htail]; subst. simpl.
  destruct (uev_lookup xi g); [|now apply IH]. simpl. constructor.
  - intro Hin. apply Hnot. eapply uev_min_keys_incl; eauto.
  - now apply IH.
Qed.

Definition beta_uev (phi : nnf) (c1 c2 : ptree) :=
  match formula_beta_type phi with
  | beta_au | beta_eu => uev_min (uev_excl phi (t_uev c1)) (t_uev c2)
  | _ => uev_min (t_uev c1) (t_uev c2)
  end.

Lemma beta_uev_keys : forall phi c1 c2,
  proper c1 -> NoDup (map fst (beta_uev phi c1 c2)).
Proof.
  intros phi c1 c2 Hp. unfold beta_uev. destruct (formula_beta_type phi);
    apply uev_min_keys_nodup; auto using uev_excl_keys_nodup, proper_uev_keys.
Qed.

Definition beta_both_open (s : doseqt) (Hr : regular s) phi
  (Hb : nnf_isbeta phi) (Hin : In phi (s_G s))
  (i1 : open_info (beta1_child phi s)) (i2 : open_info (beta2_child phi s)) : open_info s.
Proof.
  destruct i1 as [c1 [F1 [[Hp1 Hdp1] Hd1]]].
  destruct i2 as [c2 [F2 [[Hp2 Hdp2] Hd2]]].
  set (x := talt c1 c2 (formula_beta_type phi)
    (s, {| s_mrk := false; s_uev := beta_uev phi c1 c2 |}) phi).
  assert (HH : t_H x = t_H c1) by (unfold t_H; rewrite Hd1; reflexivity).
  assert (HF : filler x).
  { apply filler_parent.
    - rewrite HH. exact (filler_root_history_empty F1).
    - intros y Hy. destruct (ptree_eqdec y c1) as [->|Hne]; [exact F1|].
      assert (y = c2) by (destruct Hy; congruence). now subst y. }
  exists x, HF. split; [|reflexivity]. apply gproper_parent.
  - apply (@proper_nonjump_parent x c1 Hp1 Hr).
    + intros psi E. injection E as E. subst psi. exact Hin.
    + exact Hb.
    + split; assumption.
    + unfold x, proper_upward, beta_uev. destruct (formula_beta_type phi); reflexivity.
    + simpl; tauto.
    + exact HH.
    + apply beta_uev_keys. exact Hp1.
    + reflexivity.
  - intros y [->| ->]; now split.
Defined.

Definition beta_rule (s : doseqt) (Hr : regular s) phi
  (Hb : nnf_isbeta phi) (Hin : In phi (s_G s))
  (r1 : status (beta1_child phi s)) (r2 : status (beta2_child phi s)) : status s :=
  match r1, r2 with
  | open i1, open i2 => open (beta_both_open Hr Hb Hin i1 i2)
  | open i1, closed _ => open (@beta_single_open true s Hr phi Hb Hin i1)
  | closed _, open i2 => open (@beta_single_open false s Hr phi Hb Hin i2)
  | closed H1, closed H2 => closed (unsat_beta_children Hb Hin H1 H2)
  end.

(** Status is a dependent result; aggregation never turns a missing proof into
    Closed. A closed real successor is fatal here because sat_jump_child proves
    that every candidate in jump_child must have a satisfying successor. *)
Inductive child_results : list doseqt -> Type :=
| results_nil : child_results []
| results_cons : forall s ss, status s -> child_results ss -> child_results (s :: ss).
Arguments results_cons {s ss} _ _.

Record open_children (ss : list doseqt) : Type := {
  collected_nodes : list ptree;
  collected_sequents : map t_dose collected_nodes = ss;
  collected_proper : Forall gproper collected_nodes;
  collected_fillers : forall c, In c collected_nodes -> filler c
}.
Arguments collected_nodes {ss} _.

Fixpoint aggregate_children ss (rs : child_results ss) :
  open_children ss + {s : doseqt | In s ss /\ unsatable (s_G s)}.
Proof.
  destruct rs as [|s ss result rest].
  - left. refine {| collected_nodes := []; collected_sequents := eq_refl |}.
    + constructor.
    + intros c Hc. contradiction.
  - destruct result as [[c [Fc [Hpc Hc]]]|Hclosed].
    + destruct (aggregate_children ss rest) as [children|[bad [Hbad Hclosed]]].
      * left. refine {| collected_nodes := c :: collected_nodes children |}.
        -- simpl. rewrite Hc, (collected_sequents children). reflexivity.
        -- constructor; [exact Hpc|exact (collected_proper children)].
        -- intros y Hy. destruct (ptree_eqdec y c) as [->|Hne]; [exact Fc|].
           apply (@collected_fillers ss children y). destruct Hy; congruence.
      * right. exists bad. split; [now right|exact Hclosed].
    + right. exists s. split; [now left|exact Hclosed].
Defined.

Lemma closed_real_child_closes_parent : forall s child,
  In child (jump_child s) -> unsatable (s_G child) -> unsatable (s_G s).
Proof.
  intros s child Hin Hclosed. apply unsat_jump_child_exists. now exists child.
Qed.

Lemma real_child_history_nonempty : forall parent child,
  In child (jump_child parent) -> s_H child <> [].
Proof.
  intros parent child Hin.
  pose proof (@temporary_jump_child_history_shape parent child (@jump_child_In_temporary parent child Hin)) as HH.
  rewrite HH. discriminate.
Qed.

Lemma real_child_open_impossible : forall parent child,
  In child (jump_child parent) -> open_info child -> False.
Proof.
  intros parent child Hin Hopen.
  apply (@real_child_history_nonempty parent child Hin), (open_info_history_empty Hopen).
Qed.

Lemma status_requires_empty_history_or_unsatisfiable : forall s,
  status s -> s_H s = [] \/ unsatable (s_G s).
Proof.
  intros s [Hopen|Hclosed]; [left; now apply open_info_history_empty|now right].
Qed.

Lemma satisfiable_inherited_history_no_status : forall s,
  s_H s <> [] -> satable (s_G s) -> status s -> False.
Proof.
  intros s Hhistory [M [w [HM Hsat]]] Hstatus.
  destruct (status_requires_empty_history_or_unsatisfiable Hstatus) as [Hempty|Hclosed].
  - contradiction.
  - exact (Hclosed M w HM Hsat).
Qed.

(** Concrete legal, satisfiable state with every candidate blocked. Even with
    correct history numbering and a next principal, the existing status type
    has no inhabitant for this state. *)
Definition blocked_example_atom := var EmptyString.
Definition blocked_example : doseqt :=
  {| s_G := [anext blocked_example_atom];
     s_H := [([blocked_example_atom], 1)];
     s_R := [anext blocked_example_atom; blocked_example_atom] |}.

Lemma blocked_example_regular : regular blocked_example.
Proof.
  constructor.
  - simpl. constructor; [intro H; inversion H|constructor].
  - intros phi Hin. apply incl_cl_list_self. simpl in Hin |- *. tauto.
  - intros [G n] Hin. destruct Hin as [E|[]]. inversion E; subst.
    intros phi Hin. apply incl_cl_list_self. simpl in Hin |- *. tauto.
Qed.

Lemma blocked_example_well_formed : well_formed_seqt blocked_example.
Proof. constructor; [apply blocked_example_regular|simpl; auto]. Qed.

Lemma blocked_example_state : state_conditions blocked_example.
Proof.
  constructor.
  - intros p [E|[]]. discriminate.
  - intros phi [<-|[]]; simpl; tauto.
  - intros phi [<-|[]]; simpl; tauto.
Qed.

Lemma blocked_example_principal :
  In (anext blocked_example_atom) (s_G blocked_example) /\
  nnf_isjump (anext blocked_example_atom).
Proof. split; [now left|exact I]. Qed.

Lemma blocked_example_no_real_children : jump_child blocked_example = [].
Proof.
  unfold jump_child. cbn [temporary_jump_child unenext unanext blocked_example s_G s_H s_R].
  unfold jump_child_blocked. cbn [filter s_G].
  destruct (get_blocker_G [blocked_example_atom] blocked_example) as [Hb|Hno].
  - reflexivity.
  - exfalso. apply Hno. constructor. apply eqset_refl.
Qed.

Definition blocked_example_model : kripke :=
  {| world := unit; kseq := fun _ _ => True; val := fun _ _ => True |}.

Lemma blocked_example_satisfiable : satable (s_G blocked_example).
Proof.
  exists blocked_example_model, tt. split.
  - intros []. exists (fun _ => tt). split; [reflexivity|intro; exact I].
  - intros phi [<-|[]]. intros v Hstep. exact I.
Qed.

Theorem blocked_example_no_status : status blocked_example -> False.
Proof.
  apply satisfiable_inherited_history_no_status; [discriminate|apply blocked_example_satisfiable].
Qed.

(** Jump annotations. Gamma lists need not be duplicate-free. We remove only
    duplicate (formula,level) pairs; functional values ensure unique keys, and
    proper_upward requires eqset, so this preserves its exact specification. *)
Definition uev_pair_eqdec (x y : nnf * nat) : {x = y} + {x <> y}.
Proof. decide equality; [apply Nat.eq_dec|apply nnf_eqdec]. Defined.

Definition jump_raw_uev (s : doseqt) (cs : list ptree) : list (nnf * nat) :=
  let blocked := get_blocked_jump s (temporary_jump_child s) in
  build_jump_eu s cs blocked (unenext (s_G s)) ++
  build_jump_au cs blocked (unanext (s_G s)).

Definition jump_uev (s : doseqt) (cs : list ptree) :=
  nodup uev_pair_eqdec (jump_raw_uev s cs).

Lemma build_eu_value : forall phis s cs blocked theta n,
  In (theta,n) (build_jump_eu s cs blocked phis) ->
  nnf_iseu theta = true /\ jump_succ_value s cs blocked theta theta = Some n.
Proof.
  induction phis as [|phi phis IH]; intros s cs blocked theta n Hin; [contradiction|].
  cbn [build_jump_eu] in Hin.
  destruct (nnf_iseu phi) eqn:Hkind; [|eapply IH; eauto].
  destruct (jump_succ_value s cs blocked phi phi) eqn:Hv; [|eapply IH; eauto].
  destruct Hin as [E|Hin]; [inversion E; subst; auto|eapply IH; eauto].
Qed.

Lemma build_au_value : forall phis cs blocked theta n,
  In (theta,n) (build_jump_au cs blocked phis) ->
  nnf_isau theta = true /\ jump_au_value cs blocked theta = Some n.
Proof.
  induction phis as [|phi phis IH]; intros cs blocked theta n Hin; [contradiction|].
  cbn [build_jump_au] in Hin.
  destruct (nnf_isau phi) eqn:Hkind; [|eapply IH; eauto].
  destruct (jump_au_value cs blocked phi) eqn:Hv; [|eapply IH; eauto].
  destruct Hin as [E|Hin]; [inversion E; subst; auto|eapply IH; eauto].
Qed.

Lemma jump_raw_uev_functional : forall s cs theta n m,
  In (theta,n) (jump_raw_uev s cs) -> In (theta,m) (jump_raw_uev s cs) -> n = m.
Proof.
  intros s cs theta n m Hn Hm. unfold jump_raw_uev in Hn, Hm.
  apply in_app_or in Hn, Hm. destruct Hn as [Hn|Hn]; destruct Hm as [Hm|Hm].
  - apply build_eu_value in Hn, Hm. destruct Hn as [_ Hn], Hm as [_ Hm]. congruence.
  - apply build_eu_value in Hn. apply build_au_value in Hm.
    destruct Hn as [Hn _], Hm as [Hm _]. destruct theta; discriminate.
  - apply build_au_value in Hn. apply build_eu_value in Hm.
    destruct Hn as [Hn _], Hm as [Hm _]. destruct theta; discriminate.
  - apply build_au_value in Hn, Hm. destruct Hn as [_ Hn], Hm as [_ Hm]. congruence.
Qed.

Lemma functional_pairs_unique_keys : forall (u : list (nnf * nat)),
  NoDup u ->
  (forall theta n m, In (theta,n) u -> In (theta,m) u -> n = m) ->
  NoDup (map fst u).
Proof.
  intros u Hnd. induction Hnd as [|[theta n] u Hnot Hnd IH]; intros Hfun; simpl;
    [constructor|]. constructor.
  - intro Hin. apply in_map_iff in Hin. destruct Hin as [[xi m] [E Hin]].
    simpl in E. subst xi. assert (n = m) by (eapply Hfun; [now left|now right]).
    subst m. contradiction.
  - apply IH. intros xi a b Ha Hb. apply (Hfun xi a b); now right.
Qed.

Lemma jump_uev_keys : forall s cs, NoDup (map fst (jump_uev s cs)).
Proof.
  intros s cs. apply functional_pairs_unique_keys.
  - apply NoDup_nodup.
  - intros theta n m Hn Hm. apply nodup_In in Hn, Hm.
    eapply jump_raw_uev_functional; eauto.
Qed.

Lemma jump_uev_eqset : forall s cs, eqset (jump_uev s cs) (jump_raw_uev s cs).
Proof. intros s cs. unfold jump_uev. split; intros p Hp.
  - now apply nodup_In in Hp.
  - now apply nodup_In.
Qed.

Definition child_large_uevb (level : nat) (c : ptree) : bool :=
  existsb (fun entry =>
    if in_dec nnf_eqdec (fst entry) (t_G c)
    then Nat.ltb level (snd entry) else false) (t_uev c).

Definition jump_markb (s : doseqt) (cs : list ptree) : bool :=
  orb (existsb t_mrk cs) (existsb (child_large_uevb (List.length (s_H s))) cs).

Lemma child_large_uevb_spec : forall level c,
  child_large_uevb level c = true <->
  exists theta n, In theta (t_G c) /\ In (theta,n) (t_uev c) /\ level < n.
Proof.
  intros level c. unfold child_large_uevb. rewrite existsb_exists. split.
  - intros [[theta n] [Hin Htest]]. simpl in Htest.
    destruct (in_dec nnf_eqdec theta (t_G c)); [|discriminate].
    apply Nat.ltb_lt in Htest. exists theta, n. auto.
  - intros [theta [n [HG [Hu Hn]]]]. exists (theta,n). split; [assumption|]. simpl.
    destruct (in_dec nnf_eqdec theta (t_G c)); [now apply Nat.ltb_lt|contradiction].
Qed.

Lemma jump_markb_spec : forall s cs up xi,
  jump_markb s cs = true <-> jump_should_mark (tjump cs (s,up) xi) cs.
Proof.
  intros s cs up xi. unfold jump_markb, jump_should_mark.
  rewrite Bool.orb_true_iff. split; intros [H|H]; [now left|right|now left|right].
  - apply existsb_exists in H. destruct H as [c [Hc Hlarge]].
    apply child_large_uevb_spec in Hlarge. destruct Hlarge as [theta [n [HG [Hu Hn]]]].
    exists c, theta, n. repeat split; assumption.
  - destruct H as [c [theta [n [Hc [HG [Hu Hn]]]]]].
    apply existsb_exists. exists c. split; [assumption|].
    apply child_large_uevb_spec. exists theta,n. repeat split; assumption.
Qed.

Definition jump_node (s : doseqt) (cs : list ptree) (xi : nnf) : ptree :=
  tjump cs (s, {| s_mrk := jump_markb s cs; s_uev := jump_uev s cs |}) xi.

Lemma jump_node_upward : forall s cs xi, proper_upward (jump_node s cs xi).
Proof.
  intros s cs xi. split.
  - apply jump_markb_spec.
  - apply jump_uev_eqset.
Qed.

Lemma jump_node_downward : forall s cs xi,
  map t_dose cs = jump_child s -> proper_downward (jump_node s cs xi).
Proof. intros s cs xi H. exact H. Qed.

Lemma jump_node_marking : forall s cs xi,
  t_mrk (jump_node s cs xi) = true <-> jump_should_mark (jump_node s cs xi) cs.
Proof. intros. apply jump_markb_spec. Qed.

Lemma jump_node_unmarked_children : forall s cs xi,
  t_mrk (jump_node s cs xi) = false -> forall c, In c cs -> t_mrk c = false.
Proof.
  intros s cs xi Hmark c Hc. destruct (t_mrk c) eqn:Hm; [|reflexivity].
  assert (Hmarked : t_mrk (jump_node s cs xi) = true).
  { apply jump_node_marking. left. apply existsb_exists. exists c. auto. }
  congruence.
Qed.

Lemma jump_node_unmarked_bound : forall s cs xi c theta n,
  t_mrk (jump_node s cs xi) = false -> In c cs ->
  In theta (t_G c) -> In (theta,n) (t_uev c) -> n <= List.length (s_H s).
Proof.
  intros s cs xi c theta n Hmark Hc HG Hu.
  destruct (le_dec n (List.length (s_H s))); [assumption|].
  assert (Hmarked : t_mrk (jump_node s cs xi) = true).
  { apply jump_node_marking. right. exists c,theta,n.
    split; [exact Hc|]. split; [exact HG|]. split; [exact Hu|].
    change (List.length (s_H s) < n). lia. }
  congruence.
Qed.

Lemma history_numbering_from_levels : forall H G n,
  history_levels_ok H -> In (G,n) H -> 1 < n ->
  exists G', In (G',n-1) H.
Proof.
  intros H G n Hlevels Hin Hn.
  pose proof (@history_level_le_length H G n Hlevels Hin) as Hbound.
  destruct (@history_entry_at_level_unique H (n-1) Hlevels (ltac:(lia)))
    as [[G' m] [[Hm Heq] _]]. simpl in Heq. subst m. now exists G'.
Qed.

Lemma state_atomic_or_next : forall s, state_conditions s -> forall phi,
  In phi (s_G s) -> nnf_isatomic phi \/ nnf_isjump phi.
Proof.
  intros s Hsc phi Hin. destruct phi; simpl; auto;
    exfalso; first [exact (sc_no_alpha Hsc _ Hin I)|exact (sc_no_beta Hsc _ Hin I)].
Qed.

Lemma jump_node_proper_state : forall s cs xi,
  well_formed_seqt s -> state_conditions s ->
  map t_dose cs = jump_child s -> jump_markb s cs = false ->
  proper (jump_node s cs xi).
Proof.
  intros s cs xi [Hr Hlevels] Hsc Hd Hmark. constructor.
  - exact Hr.
  - intros phi E. discriminate.
  - exact I.
  - exact Hd.
  - apply jump_node_upward.
  - intros _. exact Hsc.
  - intros _ phi HG. exact (state_atomic_or_next Hsc phi HG).
  - intros G n HG Hn. eapply history_numbering_from_levels; eauto.
  - intros G n HG. pose proof (@history_level_positive (s_H s) G n Hlevels HG). lia.
  - apply history_levels_nodup. exact Hlevels.
  - apply jump_uev_keys.
  - exact Hmark.
Qed.

(** Compatibility wrapper; temporal Jump itself has no principal formula. *)
Lemma jump_node_proper : forall s cs xi,
  well_formed_seqt s -> state_conditions s -> nnf_isjump xi -> In xi (s_G s) ->
  map t_dose cs = jump_child s -> jump_markb s cs = false ->
  proper (jump_node s cs xi).
Proof.
  intros s cs xi Hwf Hsc Hxi Hin Hd Hmark.
  now apply jump_node_proper_state.
Qed.

Lemma jump_node_gproper : forall s cs xi,
  well_formed_seqt s -> state_conditions s -> nnf_isjump xi -> In xi (s_G s) ->
  map t_dose cs = jump_child s -> jump_markb s cs = false ->
  Forall gproper cs -> gproper (jump_node s cs xi).
Proof.
  intros s cs xi Hwf Hsc Hxi Hin Hd Hmark Hcs. apply gproper_parent.
  - now apply jump_node_proper.
  - intros c Hc. rewrite Forall_forall in Hcs. now apply Hcs.
Qed.

(** This is the executable structural phase of the jump rule. The right
    branch is a marking certificate, NOT an unsatisfiability proof. In the
    left branch the node and every real descendant are proper. The list may
    have any length; blocked candidates are computed from the parent by
    jump_raw_uev, including when the list of real children is empty. *)
Definition jump_propagate (s : doseqt) (cs : list ptree) (xi : nnf)
  (Hwf : well_formed_seqt s) (Hsc : state_conditions s)
  (Hxi : nnf_isjump xi) (Hin : In xi (s_G s))
  (Hd : map t_dose cs = jump_child s) (Hcs : Forall gproper cs) :
  {gproper (jump_node s cs xi)} +
  {t_mrk (jump_node s cs xi) = true /\ jump_should_mark (jump_node s cs xi) cs}.
Proof.
  destruct (jump_markb s cs) eqn:Hmark.
  - right. split; [exact Hmark|]. apply jump_node_marking. exact Hmark.
  - left. now apply jump_node_gproper.
Defined.

(** A pending jump retains an actual list of verified child trees. It does
    not assert the missing root filler or turn the marked case into Closed.
    This certificate is also usable with independently constructed gproper
    subtrees whose inherited history prevents them from having open_info. *)
Record pending_jump (s : doseqt) : Type := {
  pending_nodes : list ptree;
  pending_sequents : map t_dose pending_nodes = jump_child s;
  pending_children_proper : Forall gproper pending_nodes
}.
Arguments pending_nodes {s} _.

Definition jump_rule_step (s : doseqt) (results : child_results (jump_child s)) :
  status s + pending_jump s.
Proof.
  destruct (aggregate_children results) as [children|[bad [Hin Hclosed]]].
  - right. exact {| pending_nodes := collected_nodes children;
                   pending_sequents := collected_sequents children;
                   pending_children_proper := collected_proper children |}.
  - left. apply closed. exact (@closed_real_child_closes_parent s bad Hin Hclosed).
Defined.

Theorem pending_jump_correct : forall s (p : pending_jump s) xi,
  well_formed_seqt s -> state_conditions s -> nnf_isjump xi -> In xi (s_G s) ->
  let x := jump_node s (pending_nodes p) xi in
  t_dose x = s /\ proper_downward x /\ proper_upward x /\
  (t_mrk x = true <-> jump_should_mark x (pending_nodes p)) /\
  (t_mrk x = false -> gproper x).
Proof.
  intros s [cs Hd Hcs] xi Hwf Hsc Hxi Hin x. simpl in x.
  split; [reflexivity|]. split; [exact Hd|].
  split; [apply jump_node_upward|]. split; [apply jump_node_marking|].
  intro Hmark. apply jump_node_gproper; assumption.
Qed.

(** The interface obstruction is independent of marking: this satisfiable,
    fully blocked example already has an unmarked gproper node, but its
    inherited history cannot be resolved inside that node's own subtree. *)
Lemma blocked_example_node_gproper :
  gproper (jump_node blocked_example [] (anext blocked_example_atom)).
Proof.
  apply jump_node_gproper.
  - apply blocked_example_well_formed.
  - apply blocked_example_state.
  - exact I.
  - now left.
  - symmetry. apply blocked_example_no_real_children.
  - reflexivity.
  - constructor.
Qed.

Lemma blocked_example_node_no_filler :
  filler (jump_node blocked_example [] (anext blocked_example_atom)) -> False.
Proof.
  intro F. pose proof (filler_root_history_empty F) as Hempty. discriminate.
Qed.

Definition blocked_example_results : child_results (jump_child blocked_example).
Proof. rewrite blocked_example_no_real_children. exact results_nil. Defined.

(** There cannot be a total function with the requested current status
    interface, even for well-formed states and correctly typed child results.
    This theorem diagnoses the interface; it is not a rule-correctness theorem
    proved under an impossible precondition. *)
Theorem no_total_jump_status_rule :
  (forall s, well_formed_seqt s -> state_conditions s ->
   forall xi, nnf_isjump xi -> In xi (s_G s) ->
   child_results (jump_child s) -> status s) -> False.
Proof.
  intro run. apply blocked_example_no_status.
  exact (run blocked_example blocked_example_well_formed blocked_example_state
    (anext blocked_example_atom) I (or_introl eq_refl) blocked_example_results).
Qed.


(** Local recursive certificates. Only entries introduced strictly below the
    current history boundary must be resolved inside this subtree. *)
Definition history_witness (rt z : ptree) (h : list nnf * nat) :=
  {y : ptree | z <=/ y /\ y <=/ rt /\ core_node y rt /\
    eqset (t_G y) (fst h) /\ List.length (t_H y) = snd h}.

Definition local_filler (rt : ptree) :=
  forall z h, z <=/ rt -> In h (t_H z) ->
    List.length (t_H rt) < snd h -> history_witness rt z h.

Definition recursive_open_info (s : doseqt) :=
  {x : ptree & {F : local_filler x | gproper x /\ t_dose x = s}}.

Inductive recursive_status (s : doseqt) : Type :=
| recursive_open : recursive_open_info s -> recursive_status s
| recursive_closed : unsatable (s_G s) -> recursive_status s.
Arguments recursive_open {s} _.
Arguments recursive_closed {s} _.

Definition lift_history_witness rt c z h (Hc : c <=/ rt)
  (w : history_witness c z h) : history_witness rt z h.
Proof.
  destruct w as [y [Hzy [Hyc [Hcore [HG Hn]]]]]. exists y.
  split; [exact Hzy|]. split; [eapply desceq_trans; eauto|].
  split; [eapply core_node_lift; eauto|]. now split.
Defined.

Definition descendant_child_choice z x (H : z </ x) :
  {c : ptree | is_child c x /\ z <=/ c}.
Proof.
  destruct (desc_child_or_child_dec H) as [[c [Hc Hz]]|Hc].
  - exists c. split; [exact Hc|now left].
  - exists z. split; [exact Hc|apply desceq_refl].
Defined.

Definition local_filler_parent x
  (Hlevels : history_levels_ok (t_H x))
  (Fc : forall c, is_child c x -> local_filler c)
  (boundary : forall c, is_child c x -> forall z h,
     z <=/ c -> In h (t_H z) -> List.length (t_H x) < snd h ->
     snd h <= List.length (t_H c) -> history_witness x z h) : local_filler x.
Proof.
  intros z [G n] Hz Hin Hn. destruct (ptree_eqdec z x) as [->|Hne].
  - exfalso. pose proof (@history_level_le_length (t_H x) G n Hlevels Hin). simpl in Hn. lia.
  - assert (Hd : z </ x) by (destruct Hz; congruence).
    destruct (descendant_child_choice Hd) as [c [Hc Hzc]].
    destruct (le_dec n (List.length (t_H c))) as [Hle|Hgt].
    + exact (boundary c Hc z (G,n) Hzc Hin Hn Hle).
    + apply (@lift_history_witness x c z (G,n)).
      * eapply child_desceq; eauto using desceq_refl.
      * apply (Fc c Hc z (G,n) Hzc Hin). simpl. lia.
Defined.

Definition local_filler_nonjump x
  (Hlevels : history_levels_ok (t_H x))
  (HH : forall c, is_child c x -> t_H c = t_H x)
  (Fc : forall c, is_child c x -> local_filler c) : local_filler x.
Proof.
  apply (local_filler_parent Hlevels Fc).
  intros c Hc z h Hz Hin Hn Hle. rewrite (HH c Hc) in Hle. exfalso. lia.
Defined.

Definition local_filler_empty_root rt (Hp : gproper rt)
  (Hempty : t_H rt = []) (F : local_filler rt) : filler rt.
Proof.
  intros z [G n] Hz Hin. apply (F z (G,n) Hz Hin).
  rewrite Hempty. simpl.
  exact (@history_numbering_positive z (desceq_proper Hp Hz) G n Hin).
Defined.

Definition recursive_status_to_status s (Hempty : s_H s = [])
  (r : recursive_status s) : status s.
Proof.
  destruct r as [[x [F [Hp Hd]]]|Hclosed].
  - apply open. exists x.
    assert (Hx : t_H x = []) by (unfold t_H; rewrite Hd; exact Hempty).
    exists (local_filler_empty_root Hp Hx F). now split.
  - exact (closed Hclosed).
Defined.

Definition recursive_alpha_open (s : doseqt) (Hwf : well_formed_seqt s) phi
  (Ha : nnf_isalpha phi) (Hin : In phi (s_G s))
  (ci : recursive_open_info (alpha_child phi s)) : recursive_open_info s.
Proof.
  destruct Hwf as [Hr Hlevels].
  destruct ci as [c [Fc [[Hp Hdp] Hd]]].
  set (x := talpha c (s, t_upse c) phi).
  assert (HH : t_H x = t_H c) by (unfold t_H; rewrite Hd; reflexivity).
  assert (HF : local_filler x).
  { apply (local_filler_nonjump (x := x) Hlevels).
    - intros y Hy. change (y = c) in Hy. subst y. symmetry. exact HH.
    - intros y Hy. change (y = c) in Hy. now subst y. }
  exists x, HF. split; [|reflexivity].
  apply gproper_parent.
  - apply (@proper_nonjump_parent x c Hp Hr); try assumption.
    + intros psi E. injection E as E. subst psi. exact Hin.
    + split; reflexivity.
    + simpl; tauto.
    + exact (proper_uev_keys Hp).
    + exact (mrk_all_false Hp).
  - intros y Hy. change (y = c) in Hy. subst y. now split.
Defined.

Definition recursive_alpha_rule (s : doseqt) (Hwf : well_formed_seqt s) phi
  (Ha : nnf_isalpha phi) (Hin : In phi (s_G s))
  (child : recursive_status (alpha_child phi s)) : recursive_status s :=
  match child with
  | recursive_open ci => recursive_open (recursive_alpha_open Hwf Ha Hin ci)
  | recursive_closed Hclosed => recursive_closed (unsat_alpha_child Ha Hin Hclosed)
  end.


Definition recursive_beta_single_open (first : bool) (s : doseqt) (Hwf : well_formed_seqt s) phi
  (Hb : nnf_isbeta phi) (Hin : In phi (s_G s))
  (ci : recursive_open_info (beta_child first phi s)) : recursive_open_info s.
Proof.
  destruct Hwf as [Hr Hlevels].
  destruct ci as [c [Fc [[Hp Hdp] Hd]]].
  set (x := unary_beta first c s phi).
  assert (Hchildren : forall y, is_child y x -> y = c)
    by (intros y Hy; destruct first; exact Hy).
  assert (HH : t_H x = t_H c).
  { unfold t_H. rewrite Hd. destruct first; reflexivity. }
  assert (HL : history_levels_ok (t_H x)) by (destruct first; exact Hlevels).
  assert (HF : local_filler x).
  { apply (local_filler_nonjump (x := x) HL).
    - intros y Hy. rewrite (Hchildren y Hy). symmetry. exact HH.
    - intros y Hy. now rewrite (Hchildren y Hy). }
  exists x, HF. split; [|destruct first; reflexivity].
  apply gproper_parent.
  - apply (@proper_nonjump_parent x c Hp).
    + destruct first; exact Hr.
    + intros psi E. assert (phi = psi) by (destruct first; now injection E).
      subst psi. destruct first; exact Hin.
    + destruct first; exact Hb.
    + destruct first; exact Hd.
    + destruct first; reflexivity.
    + destruct first; simpl; tauto.
    + exact HH.
    + destruct first; [apply beta_fulfil_uev_keys|]; exact (proper_uev_keys Hp).
    + destruct first; exact (mrk_all_false Hp).
  - intros y Hy. rewrite (Hchildren y Hy). now split.
Defined.


Definition recursive_beta_both_open (s : doseqt) (Hwf : well_formed_seqt s) phi
  (Hb : nnf_isbeta phi) (Hin : In phi (s_G s))
  (i1 : recursive_open_info (beta1_child phi s)) (i2 : recursive_open_info (beta2_child phi s)) : recursive_open_info s.
Proof.
  destruct Hwf as [Hr Hlevels].
  destruct i1 as [c1 [F1 [[Hp1 Hdp1] Hd1]]].
  destruct i2 as [c2 [F2 [[Hp2 Hdp2] Hd2]]].
  set (x := talt c1 c2 (formula_beta_type phi)
    (s, {| s_mrk := false; s_uev := beta_uev phi c1 c2 |}) phi).
  assert (HH : t_H x = t_H c1) by (unfold t_H; rewrite Hd1; reflexivity).
  assert (HF : local_filler x).
  { apply (local_filler_nonjump (x := x) Hlevels).
    - intros y [->| ->]; unfold t_H; [rewrite Hd1|rewrite Hd2]; reflexivity.
    - intros y Hy. destruct (ptree_eqdec y c1) as [->|Hne]; [exact F1|].
      assert (y = c2) by (destruct Hy; congruence). now subst y. }
  exists x, HF. split; [|reflexivity]. apply gproper_parent.
  - apply (@proper_nonjump_parent x c1 Hp1 Hr).
    + intros psi E. injection E as E. subst psi. exact Hin.
    + exact Hb.
    + split; assumption.
    + unfold x, proper_upward, beta_uev. destruct (formula_beta_type phi); reflexivity.
    + simpl; tauto.
    + exact HH.
    + apply beta_uev_keys. exact Hp1.
    + reflexivity.
  - intros y [->| ->]; now split.
Defined.

Definition recursive_beta_rule (s : doseqt) (Hwf : well_formed_seqt s) phi
  (Hb : nnf_isbeta phi) (Hin : In phi (s_G s))
  (r1 : recursive_status (beta1_child phi s)) (r2 : recursive_status (beta2_child phi s)) : recursive_status s :=
  match r1, r2 with
  | recursive_open i1, recursive_open i2 => recursive_open (recursive_beta_both_open Hwf Hb Hin i1 i2)
  | recursive_open i1, recursive_closed _ => recursive_open (@recursive_beta_single_open true s Hwf phi Hb Hin i1)
  | recursive_closed _, recursive_open i2 => recursive_open (@recursive_beta_single_open false s Hwf phi Hb Hin i2)
  | recursive_closed H1, recursive_closed H2 => recursive_closed (unsat_beta_children Hb Hin H1 H2)
  end.



Lemma recursive_alpha_open_node : forall s Hwf phi Ha Hin ci,
  projT1 (@recursive_alpha_open s Hwf phi Ha Hin ci) =
  talpha (projT1 ci) (s, t_upse (projT1 ci)) phi.
Proof. intros s [Hr HL] phi Ha Hin [c [F [[Hp Hdp] Hd]]]. reflexivity. Qed.

Lemma recursive_beta_single_open_node : forall first s Hwf phi Hb Hin ci,
  projT1 (@recursive_beta_single_open first s Hwf phi Hb Hin ci) =
  unary_beta first (projT1 ci) s phi.
Proof. intros first s [Hr HL] phi Hb Hin [c [F [[Hp Hdp] Hd]]]. reflexivity. Qed.


(** History entries below the ancestor's boundary are inherited, with their
    actual Gamma intact. This is the alignment needed at a new jump core. *)
Lemma recursive_history_edge : forall x c,
  proper x -> is_child c x ->
  t_H c = t_H x \/
  t_H c = (t_G c, S (List.length (t_H x))) :: t_H x.
Proof.
  intros x c Hp Hc. destruct (t_isstate_dec x) as [Hj|Hnj].
  - right. now apply jump_child_history_shape.
  - left. now apply nonjump_child_history_equal.
Qed.

Lemma recursive_history_length : forall x c,
  proper x -> is_child c x -> List.length (t_H x) <= List.length (t_H c).
Proof.
  intros x c Hp Hc. destruct (@recursive_history_edge x c Hp Hc) as [H|H]; rewrite H; simpl; lia.
Qed.

Lemma inherited_history_to_parent : forall x c h,
  proper x -> is_child c x -> In h (t_H c) ->
  snd h <= List.length (t_H x) -> In h (t_H x).
Proof.
  intros x c [G n] Hp Hc Hin Hn.
  destruct (@recursive_history_edge x c Hp Hc) as [H|H]; rewrite H in Hin; [exact Hin|].
  destruct Hin as [E|Hin]; [injection E as E1 E2; simpl in Hn; lia|exact Hin].
Qed.

Lemma inherited_history_to_ancestor : forall rt z h,
  gproper rt -> z <=/ rt -> In h (t_H z) ->
  snd h <= List.length (t_H rt) -> In h (t_H rt).
Proof.
  intro rt. induction rt as [rt IH] using
    (well_founded_induction (well_founded_ltof ptree tree_size)).
  intros z h Hp [Hz| ->] Hin Hn; [|exact Hin].
  destruct (desc_desceq_child Hz) as [c [Hc Hzc]].
  eapply inherited_history_to_parent; [exact (proj1 Hp)|exact Hc| |exact Hn].
  apply (IH c (child_lt_tree_size Hc) z h (@child_gproper rt Hp c Hc) Hzc Hin).
  pose proof (@recursive_history_length rt c (proj1 Hp) Hc). lia.
Qed.

Definition local_filler_jump s cs xi
  (Hwf : well_formed_seqt s)
  (Hd : map t_dose cs = jump_child s)
  (Hcs : Forall gproper cs)
  (Fc : forall c, In c cs -> local_filler c) : local_filler (jump_node s cs xi).
Proof.
  destruct Hwf as [Hr Hlevels].
  apply (local_filler_parent (x := jump_node s cs xi) Hlevels Fc).
  intros c Hc z [G n] Hz Hin Hn Hle.
  assert (Hcandidate : In (t_dose c) (jump_child s)).
  { rewrite <- Hd. apply in_map. exact Hc. }
  pose proof (@temporary_jump_child_history_shape s (t_dose c)
    (@jump_child_In_temporary s (t_dose c) Hcandidate)) as HH.
  change (t_H c = (t_G c, S (List.length (s_H s))) :: s_H s) in HH.
  assert (Hpc : gproper c) by (rewrite Forall_forall in Hcs; now apply Hcs).
  pose proof (@inherited_history_to_ancestor c z (G,n) Hpc Hz Hin Hle) as Hentry.
  assert (E : (t_G c, S (List.length (s_H s))) = (G,n)).
  { rewrite HH in Hentry. destruct Hentry as [E|Hentry]; [exact E|].
    exfalso. pose proof (@history_level_le_length (s_H s) G n Hlevels Hentry).
    change (List.length (s_H s) < n) in Hn. lia. }
  injection E as EG En. subst G n. exists c.
  split; [exact Hz|]. split.
  - eapply child_desceq; eauto using desceq_refl.
  - split.
    + exists (jump_node s cs xi). split; [apply desceq_refl|]. now split.
    + split; [apply eqset_refl|]. rewrite HH. reflexivity.
Defined.

Inductive recursive_child_results : list doseqt -> Type :=
| recursive_results_nil : recursive_child_results []
| recursive_results_cons : forall s ss, recursive_status s -> recursive_child_results ss -> recursive_child_results (s :: ss).
Arguments recursive_results_cons {s ss} _ _.

Record recursive_open_children (ss : list doseqt) : Type := {
  recursive_collected_nodes : list ptree;
  recursive_collected_sequents : map t_dose recursive_collected_nodes = ss;
  recursive_collected_proper : Forall gproper recursive_collected_nodes;
  recursive_collected_fillers : forall c, In c recursive_collected_nodes -> local_filler c
}.
Arguments recursive_collected_nodes {ss} _.

Fixpoint recursive_aggregate_children ss (rs : recursive_child_results ss) :
  recursive_open_children ss + {s : doseqt | In s ss /\ unsatable (s_G s)}.
Proof.
  destruct rs as [|s ss result rest].
  - left. refine {| recursive_collected_nodes := []; recursive_collected_sequents := eq_refl |}.
    + constructor.
    + intros c Hc. contradiction.
  - destruct result as [[c [Fc [Hpc Hc]]]|Hclosed].
    + destruct (recursive_aggregate_children ss rest) as [children|[bad [Hbad Hclosed]]].
      * left. refine {| recursive_collected_nodes := c :: recursive_collected_nodes children |}.
        -- simpl. rewrite Hc, (recursive_collected_sequents children). reflexivity.
        -- constructor; [exact Hpc|exact (recursive_collected_proper children)].
        -- intros y Hy. destruct (ptree_eqdec y c) as [->|Hne]; [exact Fc|].
           apply (@recursive_collected_fillers ss children y). destruct Hy; congruence.
      * right. exists bad. split; [now right|exact Hclosed].
    + right. exists s. split; [now left|exact Hclosed].
Defined.


Definition recursive_jump_open s cs xi
  (Hwf : well_formed_seqt s) (Hsc : state_conditions s)
  (Hxi : nnf_isjump xi) (Hin : In xi (s_G s))
  (Hd : map t_dose cs = jump_child s) (Hcs : Forall gproper cs)
  (Fc : forall c, In c cs -> local_filler c)
  (Hmark : jump_markb s cs = false) : recursive_open_info s.
Proof.
  exists (jump_node s cs xi).
  exists (@local_filler_jump s cs xi Hwf Hd Hcs Fc). split; [|reflexivity].
  now apply jump_node_gproper.
Defined.

(** A marked intermediate node has a structural certificate, not a Closed
    result. In particular no properness of the marked parent is assumed. *)
Record recursive_marked_jump (s : doseqt) (xi : nnf) : Type := {
  marked_children : list ptree;
  marked_sequents : map t_dose marked_children = jump_child s;
  marked_children_proper : Forall gproper marked_children;
  marked_children_fillers : forall c, In c marked_children -> local_filler c;
  marked_computed : jump_markb s marked_children = true
}.

Definition recursive_jump_rule s xi
  (Hwf : well_formed_seqt s) (Hsc : state_conditions s)
  (Hxi : nnf_isjump xi) (Hin : In xi (s_G s))
  (results : recursive_child_results (jump_child s)) :
  recursive_status s + recursive_marked_jump s xi.
Proof.
  destruct (recursive_aggregate_children results) as [cs|[bad [Hb Hu]]].
  - destruct (jump_markb s (recursive_collected_nodes cs)) eqn:Hmark.
    + right. exact {| marked_children := recursive_collected_nodes cs;
        marked_sequents := recursive_collected_sequents cs;
        marked_children_proper := recursive_collected_proper cs;
        marked_children_fillers := recursive_collected_fillers cs;
        marked_computed := Hmark |}.
    + left. apply recursive_open.
      exact (@recursive_jump_open s (recursive_collected_nodes cs) xi Hwf Hsc Hxi Hin
        (recursive_collected_sequents cs) (recursive_collected_proper cs)
        (recursive_collected_fillers cs) Hmark).
  - left. apply recursive_closed. exact (@closed_real_child_closes_parent s bad Hb Hu).
Defined.

Definition looper_from_filler rt (F : filler rt) : looper rt.
Proof.
  intros x c Hx Hblocked.
  destruct (get_blocker_G (s_G c) (t_dose x)) as [[h [Hh HG]]|Hno].
  - destruct (F x h Hx Hh) as [y [Hxy [Hyr [Hcore [HyG Hlevel]]]]].
    exists y. exists h. split; [exact Hh|]. split; [exact HG|].
    split; [exact Hxy|]. split; [exact Hyr|]. split; [exact Hcore|]. now split.
  - exfalso. apply Hno. destruct Hblocked as [_ [_ [h [Hh HG]]]].
    apply InA_alt. exists (fst h). split; [apply eqset_sym; exact HG|].
    apply in_map. exact Hh.
Defined.

Definition recursive_open_to_ltree s (Hempty : s_H s = [])
  (r : recursive_open_info s) :
  {Tl : ltree | gproper (l_root Tl) /\ t_dose (l_root Tl) = s}.
Proof.
  destruct r as [x [F [Hp Hd]]].
  assert (Hx : t_H x = []) by (unfold t_H; rewrite Hd; exact Hempty).
  exists {| l_root := x;
    l_looper := looper_from_filler (local_filler_empty_root Hp Hx F) |}.
  now split.
Defined.


Definition blocked_example_recursive_open : recursive_open_info blocked_example.
Proof.
  apply (@recursive_jump_open blocked_example [] (anext blocked_example_atom)).
  - apply blocked_example_well_formed.
  - apply blocked_example_state.
  - exact I.
  - now left.
  - symmetry. apply blocked_example_no_real_children.
  - constructor.
  - intros c Hc. contradiction.
  - reflexivity.
Defined.

Theorem recursive_open_model_existence : forall s,
  s_H s = [] -> recursive_open_info s -> satable (s_G s).
Proof.
  intros s Hempty r.
  destruct (recursive_open_to_ltree Hempty r) as [Tl [Hp Hd]].
  rewrite <- Hd. exact (model_existence Tl Hp).
Qed.

(** A marked result can retain a satisfiable alternative which is absent from
    its pruned child. This example isolates the missing semantic invariant. *)
Definition postponed_atom := var EmptyString.
Definition postponed_event := eunt postponed_atom postponed_atom.
Definition postponed_parent : doseqt :=
  {| s_G := [enext postponed_event]; s_H := [];
     s_R := [enext postponed_event] |}.
Definition postponed_core : doseqt :=
  {| s_G := [postponed_event]; s_H := [([postponed_event],1)];
     s_R := s_R postponed_parent |}.
Definition postponed_beta := beta2_child postponed_event postponed_core.
Definition postponed_conj := and postponed_atom (enext postponed_event).
Definition postponed_state := alpha_child postponed_conj postponed_beta.

Lemma postponed_parent_well_formed : well_formed_seqt postponed_parent.
Proof.
  constructor; [constructor|exact I].
  - constructor.
  - intros phi Hphi. apply incl_cl_list_self. exact Hphi.
  - intros h Hh. contradiction.
Qed.

Lemma postponed_parent_state : state_conditions postponed_parent.
Proof.
  constructor.
  - intros p [H|[]]. discriminate.
  - intros phi [<-|[]]. simpl; tauto.
  - intros phi [<-|[]]. simpl; tauto.
Qed.

Lemma postponed_parent_children : jump_child postponed_parent = [postponed_core].
Proof. reflexivity. Qed.

Lemma postponed_core_well_formed : well_formed_seqt postponed_core.
Proof.
  eapply jump_child_well_formed; [apply postponed_parent_well_formed|].
  rewrite postponed_parent_children. now left.
Qed.

Lemma postponed_beta_well_formed : well_formed_seqt postponed_beta.
Proof.
  apply beta2_child_well_formed; [exact I|now left|apply postponed_core_well_formed].
Qed.

Lemma postponed_state_well_formed : well_formed_seqt postponed_state.
Proof.
  apply alpha_child_well_formed; [exact I|now left|apply postponed_beta_well_formed].
Qed.

Lemma postponed_state_conditions : state_conditions postponed_state.
Proof.
  constructor.
  - intros p Hp Hn. change (In (neg p) [postponed_atom; enext postponed_event]) in Hn.
    destruct Hn as [H|[H|[]]]; discriminate.
  - intros phi Hp. change (In phi [postponed_atom; enext postponed_event]) in Hp.
    destruct Hp as [<-|[<-|[]]]; simpl; tauto.
  - intros phi Hp. change (In phi [postponed_atom; enext postponed_event]) in Hp.
    destruct Hp as [<-|[<-|[]]]; simpl; tauto.
Qed.

Lemma postponed_state_children : jump_child postponed_state = [].
Proof.
  unfold jump_child.
  change (filter (fun child => negb (jump_child_blocked postponed_state child))
    [{| s_G := [postponed_event];
        s_H := ([postponed_event],2) :: s_H postponed_state;
        s_R := s_R postponed_state |}] = []).
  unfold jump_child_blocked. cbn [filter s_G].
  destruct (get_blocker_G [postponed_event] postponed_state) as [Hb|Hno].
  - reflexivity.
  - exfalso. apply Hno. constructor. apply eqset_refl.
Qed.

Definition postponed_leaf := jump_node postponed_state [] (enext postponed_event).
Definition postponed_alpha := talpha postponed_leaf (postponed_beta, t_upse postponed_leaf) postponed_conj.
Definition postponed_tree := unary_beta false postponed_alpha postponed_core postponed_event.

Definition postponed_leaf_info : recursive_open_info postponed_state.
Proof.
  apply (@recursive_jump_open postponed_state [] (enext postponed_event)).
  - apply postponed_state_well_formed.
  - apply postponed_state_conditions.
  - exact I.
  - right. now left.
  - symmetry. apply postponed_state_children.
  - constructor.
  - intros c Hc. contradiction.
  - reflexivity.
Defined.

Definition postponed_alpha_info : recursive_open_info postponed_beta :=
  @recursive_alpha_open postponed_beta postponed_beta_well_formed postponed_conj
    I (or_introl eq_refl) postponed_leaf_info.

Definition postponed_tree_info : recursive_open_info postponed_core :=
  @recursive_beta_single_open false postponed_core postponed_core_well_formed
    postponed_event I (or_introl eq_refl) postponed_alpha_info.

Lemma postponed_tree_info_node : projT1 postponed_tree_info = postponed_tree.
Proof.
  unfold postponed_tree_info. rewrite recursive_beta_single_open_node.
  unfold postponed_alpha_info. rewrite recursive_alpha_open_node. reflexivity.
Qed.

Lemma postponed_tree_proper : gproper postponed_tree.
Proof.
  rewrite <- postponed_tree_info_node.
  exact (proj1 (proj2_sig (projT2 postponed_tree_info))).
Qed.

Definition postponed_tree_filler : local_filler postponed_tree.
Proof.
  rewrite <- postponed_tree_info_node. exact (proj1_sig (projT2 postponed_tree_info)).
Defined.

Lemma postponed_tree_sequent : t_dose postponed_tree = postponed_core.
Proof. reflexivity. Qed.

Lemma postponed_tree_uev : t_uev postponed_tree = [(postponed_event,1)].
Proof.
  change (jump_uev postponed_state [] = [(postponed_event,1)]).
  unfold jump_uev, jump_raw_uev.
  assert (HB : get_blocked_jump postponed_state (temporary_jump_child postponed_state)
    = [([postponed_event],1)]).
  { change ((match get_blocker_G [postponed_event] postponed_state with
      | inleft h => [proj1_sig h] | inright _ => [] end) = [([postponed_event],1)]).
    destruct (get_blocker_G [postponed_event] postponed_state) as [[h [Hh HG]]|Hno].
    - assert (h = ([postponed_event],1)) by (destruct Hh as [<-|[]]; reflexivity).
      now subst h.
    - exfalso. apply Hno. constructor. apply eqset_refl. }
  rewrite HB.
  assert (HE : unenext (s_G postponed_state) = [postponed_event]) by reflexivity.
  assert (HA : unanext (s_G postponed_state) = []) by reflexivity.
  rewrite HE, HA. cbn [build_jump_eu build_jump_au].
  unfold jump_succ_value. rewrite HA. cbn [blocked_lookup].
  destruct (eqset_dec nnf_eqdec [postponed_event] [postponed_event]) as [H|H].
  - reflexivity.
  - exfalso. apply H. apply eqset_refl.
Qed.

Lemma postponed_parent_marked : jump_markb postponed_parent [postponed_tree] = true.
Proof.
  apply (@jump_markb_spec postponed_parent [postponed_tree] df_upseqt (enext postponed_event)).
  right. exists postponed_tree, postponed_event, 1.
  split; [now left|]. split; [now left|]. split.
  - rewrite postponed_tree_uev. now left.
  - exact (Nat.lt_0_succ 0).
Qed.

Lemma postponed_parent_satisfiable : satable (s_G postponed_parent).
Proof.
  exists blocked_example_model, tt. split.
  - intros []. exists (fun _ => tt). split; [reflexivity|intro; exact I].
  - intros phi [<-|[]]. exists tt. split; [exact I|].
    exists (fun _ => tt). split; [split; [reflexivity|intro; exact I]|].
    exists 0. split; [exact I|intros i Hi; lia].
Qed.


Definition postponed_marked_certificate :
  recursive_marked_jump postponed_parent (enext postponed_event).
Proof.
  refine {| marked_children := [postponed_tree] |}.
  - rewrite postponed_parent_children. reflexivity.
  - constructor; [apply postponed_tree_proper|constructor].
  - intros c Hc. assert (c = postponed_tree) by (destruct Hc; [congruence|contradiction]).
    subst c. exact postponed_tree_filler.
  - apply postponed_parent_marked.
Defined.

Theorem marked_recursive_jump_can_be_satisfiable :
  exists s xi (m : recursive_marked_jump s xi),
    well_formed_seqt s /\ state_conditions s /\ nnf_isjump xi /\
    In xi (s_G s) /\ satable (s_G s).
Proof.
  exists postponed_parent, (enext postponed_event), postponed_marked_certificate.
  split; [apply postponed_parent_well_formed|].
  split; [apply postponed_parent_state|]. split; [exact I|].
  split; [now left|apply postponed_parent_satisfiable].
Qed.

Theorem no_unconditional_marked_closure :
  (forall s xi, well_formed_seqt s -> state_conditions s ->
    nnf_isjump xi -> In xi (s_G s) -> recursive_marked_jump s xi ->
    unsatable (s_G s)) -> False.
Proof.
  intro close.
  pose proof (close postponed_parent (enext postponed_event)
    postponed_parent_well_formed postponed_parent_state I (or_introl eq_refl)
    postponed_marked_certificate) as Hu.
  destruct postponed_parent_satisfiable as [M [w [HM HG]]]. exact (Hu M w HM HG).
Qed.

(** A candidate additional invariant: unary beta nodes must retain the proof
    that their discarded branch is unsatisfiable. The current gproper field
    only checks the retained branch. This invariant is NOT assumed below and
    is not claimed sufficient by itself for the eventual UEV semantic proof. *)
Definition closed_pruned_branches (rt : ptree) : Prop :=
  forall x, x <=/ rt ->
    match x with
    | tbeta1 _ _ _ phi => unsatable (s_G (beta2_child phi (t_dose x)))
    | tbeta2 _ _ _ phi => unsatable (s_G (beta1_child phi (t_dose x)))
    | _ => True
    end.

Lemma postponed_discarded_branch_satisfiable :
  satable (s_G (beta1_child postponed_event postponed_core)).
Proof.
  exists blocked_example_model, tt. split.
  - intros []. exists (fun _ => tt). split; [reflexivity|intro; exact I].
  - intros phi Hphi. change (In phi [postponed_atom]) in Hphi.
    destruct Hphi as [<-|[]]. exact I.
Qed.

Lemma postponed_tree_lacks_pruning_certificate : ~ closed_pruned_branches postponed_tree.
Proof.
  intro H. specialize (H postponed_tree desceq_refl).
  change (unsatable (s_G (beta1_child postponed_event postponed_core))) in H.
  destruct postponed_discarded_branch_satisfiable as [M [w [HM HG]]]. exact (H M w HM HG).
Qed.


(** Beta coverage is required at EVERY node of a recursive certificate.
    Unary nodes carry semantic closure of the discarded sequent. All beta
    tags must agree with the principal, so AU exclusion cannot be selected
    for an unrelated EU/or rule. The earlier recursive types are structural
    building blocks; the covered interfaces below are the rule API. *)
Definition beta_node_coverage (x : ptree) : Prop :=
  match x with
  | tbeta1 _ k _ phi => k = formula_beta_type phi /\
      unsatable (s_G (beta2_child phi (t_dose x)))
  | tbeta2 _ k _ phi => k = formula_beta_type phi /\
      unsatable (s_G (beta1_child phi (t_dose x)))
  | talt _ _ k _ phi => k = formula_beta_type phi
  | _ => True
  end.

Definition beta_coverage (rt : ptree) : Prop :=
  forall x, x <=/ rt -> beta_node_coverage x.

Lemma beta_coverage_parent : forall rt,
  beta_node_coverage rt ->
  (forall c, is_child c rt -> beta_coverage c) -> beta_coverage rt.
Proof.
  intros rt Hr Hcs x [Hx| ->]; [|exact Hr].
  destruct (desc_desceq_child Hx) as [c [Hc Hxc]]. exact (Hcs c Hc x Hxc).
Qed.

Lemma beta_coverage_descendant : forall rt c,
  beta_coverage rt -> c <=/ rt -> beta_coverage c.
Proof. intros rt c H Hc x Hx. apply H. eapply desceq_trans; eauto. Qed.

Lemma beta_coverage_pruned : forall rt,
  beta_coverage rt -> closed_pruned_branches rt.
Proof.
  intros rt H x Hx. specialize (H x Hx).
  destruct x; simpl in *; tauto.
Qed.

Lemma beta_coverage_alpha : forall c s phi,
  beta_coverage c -> beta_coverage (talpha c (s,t_upse c) phi).
Proof.
  intros c s phi H. apply beta_coverage_parent; [exact I|]. intros y ->. exact H.
Qed.

Lemma beta_coverage_single : forall first c s phi,
  beta_coverage c -> unsatable (s_G (beta_child (negb first) phi s)) ->
  beta_coverage (unary_beta first c s phi).
Proof.
  intros first c s phi H Hu. apply beta_coverage_parent.
  - destruct first; split; [reflexivity|exact Hu|reflexivity|exact Hu].
  - intros y Hy. assert (y = c) by (destruct first; exact Hy). now subst y.
Qed.

Lemma beta_coverage_both : forall c1 c2 s phi,
  beta_coverage c1 -> beta_coverage c2 ->
  beta_coverage (talt c1 c2 (formula_beta_type phi)
    (s, {|s_mrk := false; s_uev := beta_uev phi c1 c2|}) phi).
Proof.
  intros c1 c2 s phi H1 H2. apply beta_coverage_parent; [reflexivity|].
  intros y [->| ->]; assumption.
Qed.

Lemma beta_coverage_jump : forall s cs xi,
  Forall beta_coverage cs -> beta_coverage (jump_node s cs xi).
Proof.
  intros s cs xi Hcs. apply beta_coverage_parent; [exact I|].
  intros c Hc. rewrite Forall_forall in Hcs. now apply Hcs.
Qed.

(** Coverage has semantic content: no model of a beta parent is lost by
    pruning. This applies uniformly to or, EU and AU. *)
Theorem covered_beta_semantic_choice : forall x M w,
  proper x -> beta_node_coverage x -> t_isbeta x ->
  kripke_complete M -> sat M w (t_G x) ->
  exists c, is_child c x /\ sat M w (t_G c).
Proof.
  intros x M w Hp Hcover Hbeta HM Hsat.
  pose proof (downward_ok Hp) as Hd.
  pose proof (prinform_ok Hp) as Hkind.
  destruct x as [c fs phi|c k fs phi|c k fs phi|c1 c2 k fs phi|cs fs phi];
    try contradiction.
  - exists c. split; [reflexivity|].
    change (sat M w (s_G (t_dose c))). rewrite Hd.
    eapply unsat_beta2_sat_beta1; [exact HM|exact Hkind| |exact Hsat|exact (proj2 Hcover)].
    apply (has_prinform Hp). reflexivity.
  - exists c. split; [reflexivity|].
    change (sat M w (s_G (t_dose c))). rewrite Hd.
    eapply unsat_beta1_sat_beta2; [exact HM|exact Hkind| |exact Hsat|exact (proj2 Hcover)].
    apply (has_prinform Hp). reflexivity.
  - destruct Hd as [Hd1 Hd2].
    assert (Hin : In phi (t_G (talt c1 c2 k fs phi))) by (apply (has_prinform Hp); reflexivity).
    destruct (sat_beta_children HM Hkind Hin Hsat) as [H1|H2].
    + exists c1. split; [now left|]. unfold t_G. now rewrite Hd1.
    + exists c2. split; [now right|]. unfold t_G. now rewrite Hd2.
Qed.

Definition covered_open_info (s : doseqt) :=
  {r : recursive_open_info s | beta_coverage (projT1 r)}.

Inductive covered_status (s : doseqt) : Type :=
| covered_open : covered_open_info s -> covered_status s
| covered_closed : unsatable (s_G s) -> covered_status s.
Arguments covered_open {s} _.
Arguments covered_closed {s} _.

Definition covered_alpha_open (s : doseqt) (Hwf : well_formed_seqt s) phi
  (Ha : nnf_isalpha phi) (Hin : In phi (s_G s))
  (ci : covered_open_info (alpha_child phi s)) : covered_open_info s.
Proof.
  destruct ci as [r Hcov]. exists (@recursive_alpha_open s Hwf phi Ha Hin r).
  rewrite recursive_alpha_open_node. now apply beta_coverage_alpha.
Defined.

Definition covered_alpha_rule (s : doseqt) (Hwf : well_formed_seqt s) phi
  (Ha : nnf_isalpha phi) (Hin : In phi (s_G s))
  (r : covered_status (alpha_child phi s)) : covered_status s :=
  match r with
  | covered_open i => covered_open (@covered_alpha_open s Hwf phi Ha Hin i)
  | covered_closed Hu => covered_closed (unsat_alpha_child Ha Hin Hu)
  end.

Definition covered_beta_single_open first (s : doseqt) (Hwf : well_formed_seqt s) phi
  (Hb : nnf_isbeta phi) (Hin : In phi (s_G s))
  (ci : covered_open_info (beta_child first phi s))
  (discarded : unsatable (s_G (beta_child (negb first) phi s))) : covered_open_info s.
Proof.
  destruct ci as [r Hcov]. exists (@recursive_beta_single_open first s Hwf phi Hb Hin r).
  rewrite recursive_beta_single_open_node. now apply beta_coverage_single.
Defined.

Lemma recursive_beta_both_open_node : forall s Hwf phi Hb Hin i1 i2,
  projT1 (@recursive_beta_both_open s Hwf phi Hb Hin i1 i2) =
  talt (projT1 i1) (projT1 i2) (formula_beta_type phi)
    (s, {|s_mrk := false; s_uev := beta_uev phi (projT1 i1) (projT1 i2)|}) phi.
Proof.
  intros s [Hr HL] phi Hb Hin [c1 [F1 [[Hp1 Hd1] Hs1]]] [c2 [F2 [[Hp2 Hd2] Hs2]]].
  reflexivity.
Qed.

Definition covered_beta_both_open (s : doseqt) (Hwf : well_formed_seqt s) phi
  (Hb : nnf_isbeta phi) (Hin : In phi (s_G s))
  (ci1 : covered_open_info (beta1_child phi s))
  (ci2 : covered_open_info (beta2_child phi s)) : covered_open_info s.
Proof.
  destruct ci1 as [r1 H1], ci2 as [r2 H2].
  exists (@recursive_beta_both_open s Hwf phi Hb Hin r1 r2).
  rewrite recursive_beta_both_open_node. now apply beta_coverage_both.
Defined.

Definition covered_beta_rule (s : doseqt) (Hwf : well_formed_seqt s) phi
  (Hb : nnf_isbeta phi) (Hin : In phi (s_G s))
  (r1 : covered_status (beta1_child phi s))
  (r2 : covered_status (beta2_child phi s)) : covered_status s :=
  match r1, r2 with
  | covered_open i1, covered_open i2 =>
      covered_open (@covered_beta_both_open s Hwf phi Hb Hin i1 i2)
  | covered_open i1, covered_closed H2 =>
      covered_open (@covered_beta_single_open true s Hwf phi Hb Hin i1 H2)
  | covered_closed H1, covered_open i2 =>
      covered_open (@covered_beta_single_open false s Hwf phi Hb Hin i2 H1)
  | covered_closed H1, covered_closed H2 =>
      covered_closed (unsat_beta_children Hb Hin H1 H2)
  end.

Inductive covered_child_results : list doseqt -> Type :=
| covered_results_nil : covered_child_results []
| covered_results_cons : forall s ss, covered_status s -> covered_child_results ss -> covered_child_results (s :: ss).
Arguments covered_results_cons {s ss} _ _.

Record covered_open_children (ss : list doseqt) : Type := {
  covered_collected_nodes : list ptree;
  covered_collected_sequents : map t_dose covered_collected_nodes = ss;
  covered_collected_proper : Forall gproper covered_collected_nodes;
  covered_collected_fillers : forall c, In c covered_collected_nodes -> local_filler c;
  covered_collected_coverage : Forall beta_coverage covered_collected_nodes
}.
Arguments covered_collected_nodes {ss} _.

Fixpoint covered_aggregate_children ss (rs : covered_child_results ss) :
  covered_open_children ss + {s : doseqt | In s ss /\ unsatable (s_G s)}.
Proof.
  destruct rs as [|s ss result rest].
  - left. refine {| covered_collected_nodes := []; covered_collected_sequents := eq_refl |}.
    + constructor.
    + intros c Hc. contradiction.
    + constructor.
  - destruct result as [[[c [Fc [Hpc Hc]]] Hcov]|Hclosed].
    + destruct (covered_aggregate_children ss rest) as [children|[bad [Hbad Hclosed]]].
      * left. refine {| covered_collected_nodes := c :: covered_collected_nodes children |}.
        -- simpl. rewrite Hc, (covered_collected_sequents children). reflexivity.
        -- constructor; [exact Hpc|exact (covered_collected_proper children)].
        -- intros y Hy. destruct (ptree_eqdec y c) as [->|Hne]; [exact Fc|].
           apply (@covered_collected_fillers ss children y). destruct Hy; congruence.
        -- constructor; [exact Hcov|exact (covered_collected_coverage children)].
      * right. exists bad. split; [now right|exact Hclosed].
    + right. exists s. split; [now left|exact Hclosed].
Defined.



Definition covered_jump_open s cs xi
  (Hwf : well_formed_seqt s) (Hsc : state_conditions s)
  (Hxi : nnf_isjump xi) (Hin : In xi (s_G s))
  (Hd : map t_dose cs = jump_child s) (Hcs : Forall gproper cs)
  (Fc : forall c, In c cs -> local_filler c)
  (Hcov : Forall beta_coverage cs)
  (Hmark : jump_markb s cs = false) : covered_open_info s.
Proof.
  exists (@recursive_jump_open s cs xi Hwf Hsc Hxi Hin Hd Hcs Fc Hmark).
  change (beta_coverage (jump_node s cs xi)). now apply beta_coverage_jump.
Defined.

Definition covered_marked_jump s xi :=
  {m : recursive_marked_jump s xi |
    Forall beta_coverage (@marked_children s xi m)}.

Definition covered_jump_rule s xi
  (Hwf : well_formed_seqt s) (Hsc : state_conditions s)
  (Hxi : nnf_isjump xi) (Hin : In xi (s_G s))
  (results : covered_child_results (jump_child s)) :
  covered_status s + covered_marked_jump s xi.
Proof.
  destruct (covered_aggregate_children results) as [cs|[bad [Hb Hu]]].
  - destruct (Bool.bool_dec (jump_markb s (covered_collected_nodes cs)) true) as [Hmark|Hnot].
    + right. exists {| marked_children := covered_collected_nodes cs;
        marked_sequents := covered_collected_sequents cs;
        marked_children_proper := covered_collected_proper cs;
        marked_children_fillers := covered_collected_fillers cs;
        marked_computed := Hmark |}.
      exact (covered_collected_coverage cs).
    + assert (Hmark : jump_markb s (covered_collected_nodes cs) = false)
        by (destruct (jump_markb s (covered_collected_nodes cs)); congruence).
      left. apply covered_open.
      exact (@covered_jump_open s (covered_collected_nodes cs) xi Hwf Hsc Hxi Hin
        (covered_collected_sequents cs) (covered_collected_proper cs)
        (covered_collected_fillers cs) (covered_collected_coverage cs) Hmark).
  - left. apply covered_closed. exact (@closed_real_child_closes_parent s bad Hb Hu).
Defined.

Definition covered_status_to_status s (Hempty : s_H s = [])
  (r : covered_status s) : status s.
Proof.
  apply (recursive_status_to_status Hempty).
  destruct r as [[r Hcov]|Hu]; [exact (recursive_open r)|exact (recursive_closed Hu)].
Defined.

Definition covered_open_to_ltree s (Hempty : s_H s = [])
  (r : covered_open_info s) :
  {Tl : ltree | gproper (l_root Tl) /\ t_dose (l_root Tl) = s} :=
  recursive_open_to_ltree Hempty (proj1_sig r).

Theorem covered_open_model_existence : forall s,
  s_H s = [] -> covered_open_info s -> satable (s_G s).
Proof. intros s Hempty [r Hcov]. exact (recursive_open_model_existence Hempty r). Qed.

Theorem covered_pruning_never_discards_satisfiable : forall rt c k s up phi (first : bool),
  beta_coverage rt ->
  (if first then tbeta1 c k (s,up) phi else tbeta2 c k (s,up) phi) <=/ rt ->
  ~ satable (s_G (beta_child (negb first) phi s)).
Proof.
  intros rt c k s up phi first Hcov Hx [M [w [HM HG]]].
  specialize (Hcov _ Hx). destruct first; exact (proj2 Hcov M w HM HG).
Qed.

Theorem postponed_tree_rejected_by_coverage : ~ beta_coverage postponed_tree.
Proof.
  intro H. apply postponed_tree_lacks_pruning_certificate. now apply beta_coverage_pruned.
Qed.

Theorem postponed_no_covered_certificate : forall r : covered_open_info postponed_core,
  projT1 (proj1_sig r) <> postponed_tree.
Proof.
  intros [r Hcov] E. simpl in E. rewrite E in Hcov.
  exact (postponed_tree_rejected_by_coverage Hcov).
Qed.


(** Regression with both EU branches retained. A second, persistent obligation
    reintroduces EX theta even on the branch fulfilling theta now. The former
    EU minimum conflated those occurrences. The same tree shape now uses the
    repaired reset and returns Open. No satisfiable branch is pruned. *)
Definition covered_loop_guard := abef nnf_false (anext (neg_nnf postponed_event)).
Definition covered_loop_parent : doseqt :=
  {| s_G := [enext postponed_event; anext covered_loop_guard]; s_H := [];
     s_R := [enext postponed_event; anext covered_loop_guard] |}.
Definition covered_loop_core : doseqt :=
  {| s_G := [postponed_event; covered_loop_guard];
     s_H := [([postponed_event; covered_loop_guard],1)];
     s_R := s_R covered_loop_parent |}.
Definition covered_loop_expansion := alpha_child covered_loop_guard covered_loop_core.
Definition covered_loop_choice := or nnf_false (anext covered_loop_guard).
Definition covered_loop_beta := beta2_child covered_loop_choice covered_loop_expansion.
Definition covered_loop_fulfil := beta1_child postponed_event covered_loop_beta.
Definition covered_loop_delay := beta2_child postponed_event covered_loop_beta.
Definition covered_loop_delay_state := alpha_child postponed_conj covered_loop_delay.

Lemma covered_loop_parent_wf : well_formed_seqt covered_loop_parent.
Proof.
  constructor; [constructor|exact I].
  - constructor.
  - intros phi Hphi. apply incl_cl_list_self. exact Hphi.
  - intros h Hh. contradiction.
Qed.

Lemma covered_loop_parent_sc : state_conditions covered_loop_parent.
Proof.
  constructor.
  - intros p [H|[H|[]]]; discriminate.
  - intros phi [<-|[<-|[]]]; simpl; tauto.
  - intros phi [<-|[<-|[]]]; simpl; tauto.
Qed.

Lemma covered_loop_parent_children : jump_child covered_loop_parent = [covered_loop_core].
Proof. reflexivity. Qed.

Lemma covered_loop_core_wf : well_formed_seqt covered_loop_core.
Proof.
  eapply jump_child_well_formed; [apply covered_loop_parent_wf|].
  rewrite covered_loop_parent_children. now left.
Qed.

Lemma covered_loop_expansion_wf : well_formed_seqt covered_loop_expansion.
Proof.
  apply alpha_child_well_formed; [exact I|right; now left|apply covered_loop_core_wf].
Qed.

Lemma covered_loop_beta_wf : well_formed_seqt covered_loop_beta.
Proof.
  apply beta2_child_well_formed; [exact I|right; now left|apply covered_loop_expansion_wf].
Qed.

Lemma covered_loop_event_in_beta : In postponed_event (s_G covered_loop_beta).
Proof. right. right. now left. Qed.

Lemma covered_loop_fulfil_wf : well_formed_seqt covered_loop_fulfil.
Proof.
  apply beta1_child_well_formed; [exact I|apply covered_loop_event_in_beta|apply covered_loop_beta_wf].
Qed.

Lemma covered_loop_delay_wf : well_formed_seqt covered_loop_delay.
Proof.
  apply beta2_child_well_formed; [exact I|apply covered_loop_event_in_beta|apply covered_loop_beta_wf].
Qed.

Lemma covered_loop_delay_state_wf : well_formed_seqt covered_loop_delay_state.
Proof.
  apply alpha_child_well_formed; [exact I|now left|apply covered_loop_delay_wf].
Qed.

Lemma covered_loop_fulfil_sc : state_conditions covered_loop_fulfil.
Proof.
  constructor.
  - intros p Hp Hn. change (In (neg p) [postponed_atom; anext covered_loop_guard; enext postponed_event]) in Hn.
    destruct Hn as [H|[H|[H|[]]]]; discriminate.
  - intros phi H. change (In phi [postponed_atom; anext covered_loop_guard; enext postponed_event]) in H.
    destruct H as [<-|[<-|[<-|[]]]]; simpl; tauto.
  - intros phi H. change (In phi [postponed_atom; anext covered_loop_guard; enext postponed_event]) in H.
    destruct H as [<-|[<-|[<-|[]]]]; simpl; tauto.
Qed.

Lemma covered_loop_delay_state_sc : state_conditions covered_loop_delay_state.
Proof.
  constructor.
  - intros p Hp Hn. change (In (neg p) [postponed_atom; enext postponed_event; anext covered_loop_guard; enext postponed_event]) in Hn.
    destruct Hn as [H|[H|[H|[H|[]]]]]; discriminate.
  - intros phi H. change (In phi [postponed_atom; enext postponed_event; anext covered_loop_guard; enext postponed_event]) in H.
    destruct H as [<-|[<-|[<-|[<-|[]]]]]; simpl; tauto.
  - intros phi H. change (In phi [postponed_atom; enext postponed_event; anext covered_loop_guard; enext postponed_event]) in H.
    destruct H as [<-|[<-|[<-|[<-|[]]]]]; simpl; tauto.
Qed.

Lemma singleton_history_blocks : forall s D,
  s_H s = [(D,1)] ->
  jump_child_blocked s {|s_G := D; s_H := (D,2)::s_H s; s_R := s_R s|} = true.
Proof.
  intros s D HH. unfold jump_child_blocked. simpl.
  destruct (get_blocker_G D s) as [H|H]; [reflexivity|].
  exfalso. apply H. rewrite HH. constructor. apply eqset_refl.
Qed.

Lemma covered_loop_fulfil_children : jump_child covered_loop_fulfil = [].
Proof.
  unfold jump_child.
  change (filter (fun c => negb (jump_child_blocked covered_loop_fulfil c))
    [{|s_G := [postponed_event; covered_loop_guard];
       s_H := ([postponed_event; covered_loop_guard],2)::s_H covered_loop_fulfil;
       s_R := s_R covered_loop_fulfil|}] = []).
  cbn [filter]. rewrite (@singleton_history_blocks covered_loop_fulfil [postponed_event; covered_loop_guard] eq_refl). reflexivity.
Qed.

Lemma covered_loop_delay_children : jump_child covered_loop_delay_state = [].
Proof.
  unfold jump_child.
  set (c := {|s_G := [postponed_event; covered_loop_guard];
       s_H := ([postponed_event; covered_loop_guard],2)::s_H covered_loop_delay_state;
       s_R := s_R covered_loop_delay_state|}).
  change (filter (fun c => negb (jump_child_blocked covered_loop_delay_state c)) [c;c] = []).
  assert (H : jump_child_blocked covered_loop_delay_state c = true)
    by (apply singleton_history_blocks; reflexivity).
  simpl. rewrite H. reflexivity.
Qed.

Definition covered_loop_fulfil_info : covered_open_info covered_loop_fulfil.
Proof.
  apply (@covered_jump_open covered_loop_fulfil [] (enext postponed_event)).
  - apply covered_loop_fulfil_wf.
  - apply covered_loop_fulfil_sc.
  - exact I.
  - right. right. now left.
  - symmetry. apply covered_loop_fulfil_children.
  - constructor.
  - intros c Hc. contradiction.
  - constructor.
  - reflexivity.
Defined.

Definition covered_loop_delay_state_info : covered_open_info covered_loop_delay_state.
Proof.
  apply (@covered_jump_open covered_loop_delay_state [] (enext postponed_event)).
  - apply covered_loop_delay_state_wf.
  - apply covered_loop_delay_state_sc.
  - exact I.
  - right. now left.
  - symmetry. apply covered_loop_delay_children.
  - constructor.
  - intros c Hc. contradiction.
  - constructor.
  - reflexivity.
Defined.

Definition covered_loop_delay_info : covered_open_info covered_loop_delay :=
  @covered_alpha_open covered_loop_delay covered_loop_delay_wf postponed_conj I
    (or_introl eq_refl) covered_loop_delay_state_info.

Definition covered_loop_beta_info : covered_open_info covered_loop_beta :=
  @covered_beta_both_open covered_loop_beta covered_loop_beta_wf postponed_event I
    covered_loop_event_in_beta covered_loop_fulfil_info covered_loop_delay_info.

Lemma covered_loop_discarded_false :
  unsatable (s_G (beta1_child covered_loop_choice covered_loop_expansion)).
Proof.
  intros M w HM Hsat. apply (@nnf_false_is_false M w). apply Hsat. now left.
Qed.

Definition covered_loop_expansion_info : covered_open_info covered_loop_expansion :=
  @covered_beta_single_open false covered_loop_expansion covered_loop_expansion_wf
    covered_loop_choice I (or_intror (or_introl eq_refl))
    covered_loop_beta_info covered_loop_discarded_false.

Definition covered_loop_core_info : covered_open_info covered_loop_core :=
  @covered_alpha_open covered_loop_core covered_loop_core_wf covered_loop_guard I
    (or_intror (or_introl eq_refl)) covered_loop_expansion_info.


Lemma covered_alpha_open_node : forall s Hwf phi Ha Hin ci,
  projT1 (proj1_sig (@covered_alpha_open s Hwf phi Ha Hin ci)) =
  talpha (projT1 (proj1_sig ci)) (s,t_upse (projT1 (proj1_sig ci))) phi.
Proof. intros s Hwf phi Ha Hin [r H]. apply recursive_alpha_open_node. Qed.

Lemma covered_beta_single_open_node : forall first s Hwf phi Hb Hin ci Hu,
  projT1 (proj1_sig (@covered_beta_single_open first s Hwf phi Hb Hin ci Hu)) =
  unary_beta first (projT1 (proj1_sig ci)) s phi.
Proof. intros first s Hwf phi Hb Hin [r H] Hu. apply recursive_beta_single_open_node. Qed.

Lemma covered_beta_both_open_node : forall s Hwf phi Hb Hin ci1 ci2,
  projT1 (proj1_sig (@covered_beta_both_open s Hwf phi Hb Hin ci1 ci2)) =
  talt (projT1 (proj1_sig ci1)) (projT1 (proj1_sig ci2)) (formula_beta_type phi)
    (s, {|s_mrk := false;
      s_uev := beta_uev phi (projT1 (proj1_sig ci1)) (projT1 (proj1_sig ci2))|}) phi.
Proof. intros s Hwf phi Hb Hin [r1 H1] [r2 H2]. apply recursive_beta_both_open_node. Qed.

Definition covered_loop_leaf1 := jump_node covered_loop_fulfil [] (enext postponed_event).
Definition covered_loop_leaf2 := jump_node covered_loop_delay_state [] (enext postponed_event).
Definition covered_loop_alpha := talpha covered_loop_leaf2
  (covered_loop_delay,t_upse covered_loop_leaf2) postponed_conj.
Definition covered_loop_alt := talt covered_loop_leaf1 covered_loop_alpha beta_eu
  (covered_loop_beta, {|s_mrk := false;
    s_uev := beta_uev postponed_event covered_loop_leaf1 covered_loop_alpha|}) postponed_event.
Definition covered_loop_unary := unary_beta false covered_loop_alt covered_loop_expansion covered_loop_choice.
Definition covered_loop_tree := talpha covered_loop_unary
  (covered_loop_core,t_upse covered_loop_unary) covered_loop_guard.

Lemma covered_loop_info_node : projT1 (proj1_sig covered_loop_core_info) = covered_loop_tree.
Proof.
  unfold covered_loop_core_info. rewrite covered_alpha_open_node.
  unfold covered_loop_expansion_info. rewrite covered_beta_single_open_node.
  unfold covered_loop_beta_info. rewrite covered_beta_both_open_node.
  unfold covered_loop_delay_info. rewrite covered_alpha_open_node. reflexivity.
Qed.

Lemma singleton_history_blocked_values : forall s cs D,
  s_H s = [(D,1)] -> Forall (fun c => s_G c = D) cs ->
  get_blocked_jump s cs = repeat (D,1) (List.length cs).
Proof.
  intros s cs D HH HC. induction HC as [|c cs HG HC IH]; [reflexivity|].
  cbn [get_blocked_jump]. rewrite HG.
  destruct (get_blocker_G D s) as [[h [Hh Heq]]|Hno].
  - assert (h = (D,1)) by (rewrite HH in Hh; destruct Hh as [<-|[]]; reflexivity).
    subst h. simpl. now rewrite IH.
  - exfalso. apply Hno. rewrite HH. constructor. apply eqset_refl.
Qed.

Lemma repeated_blocked_lookup : forall D n k,
  blocked_lookup D (repeat (D,n) (S k)) = Some n.
Proof.
  intros D n k. cbn [repeat blocked_lookup].
  destruct (eqset_dec nnf_eqdec D D) as [H|H]; [reflexivity|].
  exfalso. apply H. apply eqset_refl.
Qed.

Lemma covered_loop_leaf1_uev : t_uev covered_loop_leaf1 = [(postponed_event,1)].
Proof.
  change (jump_uev covered_loop_fulfil [] = [(postponed_event,1)]).
  unfold jump_uev, jump_raw_uev.
  assert (HB : get_blocked_jump covered_loop_fulfil (temporary_jump_child covered_loop_fulfil)
    = repeat ([postponed_event; covered_loop_guard],1) 1).
  { apply singleton_history_blocked_values; [reflexivity|].
    change (Forall (fun c => s_G c = [postponed_event; covered_loop_guard])
      [{|s_G := [postponed_event;covered_loop_guard];
         s_H := ([postponed_event;covered_loop_guard],2)::s_H covered_loop_fulfil;
         s_R := s_R covered_loop_fulfil|}]). repeat constructor. }
  rewrite HB.
  assert (HE : unenext (s_G covered_loop_fulfil) = [postponed_event]) by reflexivity.
  assert (HA : unanext (s_G covered_loop_fulfil) = [covered_loop_guard]) by reflexivity.
  rewrite HE, HA. cbn [build_jump_eu build_jump_au].
  unfold jump_succ_value. rewrite HA, repeated_blocked_lookup. reflexivity.
Qed.

Lemma covered_loop_leaf2_uev : t_uev covered_loop_leaf2 = [(postponed_event,1)].
Proof.
  change (jump_uev covered_loop_delay_state [] = [(postponed_event,1)]).
  unfold jump_uev, jump_raw_uev.
  assert (HB : get_blocked_jump covered_loop_delay_state (temporary_jump_child covered_loop_delay_state)
    = repeat ([postponed_event; covered_loop_guard],1) 2).
  { apply singleton_history_blocked_values; [reflexivity|].
    set (c := {|s_G := [postponed_event;covered_loop_guard];
         s_H := ([postponed_event;covered_loop_guard],2)::s_H covered_loop_delay_state;
         s_R := s_R covered_loop_delay_state|}).
    change (Forall (fun c => s_G c = [postponed_event; covered_loop_guard]) [c;c]).
    repeat constructor. }
  rewrite HB.
  assert (HE : unenext (s_G covered_loop_delay_state) = [postponed_event;postponed_event]) by reflexivity.
  assert (HA : unanext (s_G covered_loop_delay_state) = [covered_loop_guard]) by reflexivity.
  rewrite HE, HA. cbn [build_jump_eu build_jump_au].
  unfold jump_succ_value. rewrite HA, repeated_blocked_lookup. reflexivity.
Qed.

Lemma covered_loop_tree_uev : t_uev covered_loop_tree = [].
Proof.
  change (uev_min (uev_excl postponed_event (t_uev covered_loop_leaf1))
    (t_uev covered_loop_leaf2) = []).
  rewrite covered_loop_leaf1_uev, covered_loop_leaf2_uev. reflexivity.
Qed.

Lemma covered_loop_unmarked : jump_markb covered_loop_parent [covered_loop_tree] = false.
Proof.
  unfold jump_markb, child_large_uevb. cbn [existsb].
  rewrite covered_loop_tree_uev. reflexivity.
Qed.

Lemma covered_loop_parent_satisfiable : satable (s_G covered_loop_parent).
Proof.
  assert (HT : force blocked_example_model tt postponed_event).
  { exists (fun _ => tt). split; [split; [reflexivity|intro; exact I]|].
    exists 0. split; [exact I|intros i Hi; lia]. }
  assert (HG : force blocked_example_model tt covered_loop_guard).
  { intros si Hsi k Hbad. destruct (si k).
    exfalso. exact (@force_neg_not blocked_example_model tt postponed_event (Hbad tt I) HT). }
  exists blocked_example_model, tt. split.
  - intros []. exists (fun _ => tt). split; [reflexivity|intro; exact I].
  - intros phi [<-|[<-|[]]].
    + exists tt. now split.
    + intros [] Hstep. exact HG.
Qed.

Definition covered_loop_results : covered_child_results (jump_child covered_loop_parent) :=
  covered_results_cons (covered_open covered_loop_core_info) covered_results_nil.

Theorem covered_loop_rule_returns_open : exists i,
  @covered_jump_rule covered_loop_parent (enext postponed_event)
    covered_loop_parent_wf covered_loop_parent_sc I (or_introl eq_refl)
    covered_loop_results = inl (covered_open i).
Proof.
  pose proof covered_loop_info_node as Hnode.
  unfold covered_jump_rule, covered_loop_results.
  remember covered_loop_core_info as ci eqn:E in *.
  destruct ci as [[c [F [Hp Hd]]] Hcov]. cbn in Hnode. subst c.
  cbn [covered_aggregate_children covered_collected_nodes].
  destruct (Bool.bool_dec (jump_markb covered_loop_parent [covered_loop_tree]) true) as [Hmark|Hnot].
  - exfalso. pose proof covered_loop_unmarked. congruence.
  - eexists. reflexivity.
Qed.

Lemma covered_loop_fulfil_now :
  In postponed_atom (t_G covered_loop_leaf1) /\
  In (postponed_event,1) (t_uev covered_loop_leaf1).
Proof. split; [now left|rewrite covered_loop_leaf1_uev; now left]. Qed.

(** Regression B keeps its original well-formed sequents, blocked leaves,
    full beta coverage and satisfiable model. Only the propagation result
    changes: the fulfilled principal key no longer reaches the core. *)
Theorem covered_eu_principal_reset :
  eqset (t_uev covered_loop_alt)
      (uev_min (uev_excl postponed_event (t_uev covered_loop_leaf1))
        (t_uev covered_loop_alpha)).
Proof. apply eqset_refl. Qed.


(** Uniform reset laws: both unary fulfilment and the first alternative of
    either until rule discharge the principal; unrelated keys are unchanged. *)
Lemma beta_fulfil_other_lookup : forall u theta xi,
  theta <> xi -> uev_lookup theta (beta_fulfil_uev xi u) = uev_lookup theta u.
Proof.
  intros u theta xi Hne. destruct xi; simpl; try reflexivity;
    now apply uev_excl_other_lookup.
Qed.

Lemma beta_fulfil_until_absent : forall phi psi (b : bool) u n,
  NoDup (map fst u) ->
  ~ In ((if b then aunt phi psi else eunt phi psi),n)
    (beta_fulfil_uev (if b then aunt phi psi else eunt phi psi) u).
Proof.
  intros phi psi b u n Hnd. destruct b; simpl; now apply uev_excl_no_key.
Qed.

Lemma unary_until_fulfil_absent : forall phi psi (b : bool) c s n,
  proper c ->
  ~ In ((if b then aunt phi psi else eunt phi psi),n)
    (t_uev (unary_beta true c s (if b then aunt phi psi else eunt phi psi))).
Proof.
  intros phi psi b c s n Hp. apply beta_fulfil_until_absent. exact (proper_uev_keys Hp).
Qed.

Lemma both_until_fulfil_absent : forall phi psi (b : bool) c1 c2 n,
  proper c1 ->
  ~ In ((if b then aunt phi psi else eunt phi psi),n)
    (beta_uev (if b then aunt phi psi else eunt phi psi) c1 c2).
Proof.
  intros phi psi b c1 c2 n Hp Hin. destruct b; simpl in Hin.
  all: apply uev_min_source in Hin; destruct Hin as [k [m [Hk _]]].
  all: eapply uev_excl_no_key; [exact (proper_uev_keys Hp)|exact Hk].
Qed.

Lemma postpone_uev_unchanged : forall c s phi,
  t_uev (unary_beta false c s phi) = t_uev c.
Proof. reflexivity. Qed.

Lemma unary_boolean_uev_unchanged : forall c s phi psi,
  t_uev (unary_beta true c s (or phi psi)) = t_uev c.
Proof. reflexivity. Qed.

(** The exact regression input now produces an original global status and
    ltree, not merely a structurally different or uninhabitable certificate. *)
Definition covered_loop_open_result : covered_open_info covered_loop_parent.
Proof.
  destruct (covered_jump_rule (enext postponed_event) covered_loop_parent_wf
    covered_loop_parent_sc I (or_introl eq_refl) covered_loop_results) as [r|m] eqn:E.
  - destruct r as [i|Hu]; [exact i|]. exfalso.
    destruct covered_loop_parent_satisfiable as [M [w [HM HG]]]. exact (Hu M w HM HG).
  - exfalso. destruct covered_loop_rule_returns_open as [i Hi]. rewrite E in Hi. discriminate.
Defined.

Definition covered_loop_global_tree :
  {Tl : ltree | gproper (l_root Tl) /\ t_dose (l_root Tl) = covered_loop_parent} :=
  @covered_open_to_ltree covered_loop_parent eq_refl covered_loop_open_result.

Theorem covered_loop_model_after_repair : satable (s_G covered_loop_parent).
Proof. exact (@covered_open_model_existence covered_loop_parent eq_refl covered_loop_open_result). Qed.

Lemma uev_excl_pair_incl : forall u xi theta n,
  In (theta,n) (uev_excl xi u) -> In (theta,n) u.
Proof.
  induction u as [|[eta k] u IH]; intros xi theta n Hin; [contradiction|].
  simpl in Hin. destruct (nnf_eqdec xi eta).
  - now right.
  - destruct Hin as [Hin|Hin]; [now left|right; eapply IH; eauto].
Qed.

Lemma beta_fulfil_pair_incl : forall u xi theta n,
  In (theta,n) (beta_fulfil_uev xi u) -> In (theta,n) u.
Proof.
  intros u xi theta n H. destruct xi; simpl in H; try exact H;
    eapply uev_excl_pair_incl; eauto.
Qed.

(** A concrete semantic progress lemma towards marked closure: satisfaction
    and any still-present UEV obligation pass together through a non-temporal
    expansion. Until fulfilment cannot pass its own key, by the laws above. *)
Theorem covered_nonjump_uev_step : forall x M w theta n,
  proper x -> beta_node_coverage x -> ~ t_isjump x ->
  kripke_complete M -> sat M w (t_G x) -> In (theta,n) (t_uev x) ->
  exists c k, is_child c x /\ sat M w (t_G c) /\
    In (theta,k) (t_uev c) /\ n <= k.
Proof.
  intros x M w theta n Hp HC Hnj HM HG HU.
  pose proof (downward_ok Hp) as Hd. pose proof (upward_ok Hp) as Hu.
  pose proof (prinform_ok Hp) as Hkind.
  assert (Hprincipal : forall phi, t_prinform x = Some phi -> In phi (t_G x))
    by exact (has_prinform Hp).
  destruct x as [c fs phi|c bt fs phi|c bt fs phi|c1 c2 bt fs phi|cs fs phi];
    [| | | |contradiction].
  - exists c,n. split; [reflexivity|]. split.
    + unfold t_G. rewrite Hd. eapply sat_alpha_child; [exact HM|exact Hkind|apply Hprincipal; reflexivity|exact HG].
    + split; [rewrite (proj1 Hu) in HU; exact HU|lia].
  - exists c,n. split; [reflexivity|]. split.
    + unfold t_G. rewrite Hd. eapply unsat_beta2_sat_beta1; [exact HM|exact Hkind|apply Hprincipal; reflexivity|exact HG|exact (proj2 HC)].
    + split; [rewrite Hu in HU; eapply beta_fulfil_pair_incl; exact HU|lia].
  - exists c,n. split; [reflexivity|]. split.
    + unfold t_G. rewrite Hd. eapply unsat_beta1_sat_beta2; [exact HM|exact Hkind|apply Hprincipal; reflexivity|exact HG|exact (proj2 HC)].
    + split; [rewrite Hu in HU; exact HU|lia].
  - destruct Hd as [Hd1 Hd2].
    assert (Hin : In phi (t_G (talt c1 c2 bt fs phi))) by (apply Hprincipal; reflexivity).
    assert (Hkeys : exists a b, In (theta,a) (t_uev c1) /\ In (theta,b) (t_uev c2) /\ n = Nat.min a b).
    { destruct bt; simpl in Hu; rewrite Hu in HU; apply uev_min_source in HU;
        destruct HU as [a [b [Ha [Hb Hn]]]]; exists a,b; split;
        [exact Ha|auto|eapply uev_excl_pair_incl; exact Ha|auto|eapply uev_excl_pair_incl; exact Ha|auto]. }
    destruct Hkeys as [a [b [Ha [Hb Hn]]]].
    destruct (sat_beta_children HM Hkind Hin HG) as [H1|H2].
    + exists c1,a. split; [now left|]. split; [unfold t_G; now rewrite Hd1|]. split; [exact Ha|lia].
    + exists c2,b. split; [now right|]. split; [unfold t_G; now rewrite Hd2|]. split; [exact Hb|lia].
Qed.


Theorem covered_uev_reaches_state : forall rt M w theta n,
  gproper rt -> beta_coverage rt -> kripke_complete M ->
  sat M w (t_G rt) -> In (theta,n) (t_uev rt) ->
  exists z k, z <=/ rt /\ t_isjump z /\ t_H z = t_H rt /\
    sat M w (t_G z) /\ In (theta,k) (t_uev z) /\ n <= k.
Proof.
  intro rt. induction rt as [rt IH] using
    (well_founded_induction (well_founded_ltof ptree tree_size)).
  intros M w theta n Hp HC HM HG HU.
  destruct (t_isstate_dec rt) as [Hj|Hnj].
  - exists rt,n. split; [apply desceq_refl|]. split; [exact Hj|].
    split; [reflexivity|]. split; [exact HG|]. now split.
  - destruct (@covered_nonjump_uev_step rt M w theta n (proj1 Hp)
      (HC rt desceq_refl) Hnj HM HG HU) as [c [m [Hc [HGc [HUc Hnm]]]]].
    assert (Hcr : c <=/ rt) by (eapply child_desceq; eauto using desceq_refl).
    destruct (IH c (child_lt_tree_size Hc) M w theta m
      (@child_gproper rt Hp c Hc) (@beta_coverage_descendant rt c HC Hcr)
      HM HGc HUc) as [z [k [Hz [Hj [HH [HGz [HUz Hmk]]]]]]].
    exists z,k. split; [eapply desceq_trans; eauto|]. split; [exact Hj|].
    split.
    + rewrite HH. exact (@nonjump_child_history_equal rt c (proj1 Hp) Hnj Hc).
    + split; [exact HGz|]. split; [exact HUz|lia].
Qed.

Lemma covered_eu_postpone_not_now : forall c bt fs phi psi M w,
  beta_node_coverage (tbeta2 c bt fs (eunt phi psi)) ->
  kripke_complete M -> sat M w (s_G (fst fs)) -> ~ force M w psi.
Proof.
  intros c bt fs phi psi M w HC HM HG.
  eapply unsat_beta1_not_force_psi_eunt; [exact HM|exact HG|exact (proj2 HC)].
Qed.

Lemma covered_au_postpone_not_now : forall c bt fs phi psi M w,
  beta_node_coverage (tbeta2 c bt fs (aunt phi psi)) ->
  kripke_complete M -> sat M w (s_G (fst fs)) -> ~ force M w psi.
Proof.
  intros c bt fs phi psi M w HC HM HG.
  eapply unsat_beta1_not_force_psi_aunt; [exact HM|exact HG|exact (proj2 HC)].
Qed.

Definition eu_witness_length (M : kripke) (w : world M) phi psi k : Prop :=
  exists si, path_reachable si w /\ force M (si k) psi /\
    forall i, i < k -> force M (si i) phi.

Lemma eu_witness_decreases : forall M w phi psi k,
  eu_witness_length M w phi psi k -> ~ force M w psi ->
  exists v j, k = S j /\ kseq M w v /\ eu_witness_length M v phi psi j.
Proof.
  intros M w phi psi k [si [[H0 Hstep] [Hpsi Hphi]]] Hno.
  destruct k as [|j].
  - rewrite H0 in Hpsi. contradiction.
  - exists (si 1),j. split; [reflexivity|]. split.
    + rewrite <- H0. exact (Hstep 0).
    + exists (fun i => si (S i)). split.
      * split; [reflexivity|intro i; apply Hstep].
      * split; [exact Hpsi|]. intros i Hi. apply Hphi. lia.
Qed.

(** This reduction does not assume properness of the marked parent. Every
    hypothetical model of its Gamma provides a satisfying *real core* with
    a high UEV. The remaining closure proof must rule out that core using
    semantic progress through real and blocked successors. *)
Theorem covered_marked_satisfying_core : forall s xi
  (r : covered_marked_jump s xi) M w,
  well_formed_seqt s -> kripke_complete M -> sat M w (s_G s) ->
  exists c v theta n,
    In c (@marked_children s xi (proj1_sig r)) /\
    kseq M w v /\ sat M v (t_G c) /\
    In theta (t_G c) /\ In (theta,n) (t_uev c) /\
    List.length (s_H s) < n /\
    t_H c = (t_G c,S (List.length (s_H s))) :: s_H s /\
    well_formed_seqt (t_dose c).
Proof.
  intros s xi [r HC] M w Hwf HM HG.
  destruct r as [cs Hd Hcs HF Hmark]. simpl.
  pose proof (proj1 (@jump_markb_spec s cs df_upseqt xi) Hmark) as HMk.
  destruct HMk as [Hchild|Hlarge].
  - apply existsb_exists in Hchild. destruct Hchild as [c [Hc Htrue]].
    pose proof Hcs as Hall. rewrite Forall_forall in Hall.
    pose proof (mrk_all_false (proj1 (Hall c Hc))) as Hfalse. congruence.
  - destruct Hlarge as [c [theta [n [Hc [Htheta [HU Hn]]]]]].
    assert (Hcandidate : In (t_dose c) (jump_child s)) by
      (rewrite <- Hd; apply in_map; exact Hc).
    destruct (sat_jump_child HM HG Hcandidate) as [v [Hstep HGc]].
    exists c,v,theta,n. split; [exact Hc|]. split; [exact Hstep|].
    split; [exact HGc|]. split; [exact Htheta|]. split; [exact HU|].
    split; [exact Hn|]. split.
    + exact (@temporary_jump_child_history_shape s (t_dose c)
        (@jump_child_In_temporary s (t_dose c) Hcandidate)).
    + eapply jump_child_well_formed; eauto.
Qed.

(** Semantic progress for live until obligations. The EU core bound and
    the precise remaining AU obligation appear below. *)

Lemma covered_until_principal_not_now : forall x (b : bool) phi psi n M w,
  gproper x -> beta_node_coverage x ->
  t_prinform x = Some (if b then aunt phi psi else eunt phi psi) ->
  kripke_complete M -> sat M w (t_G x) ->
  In ((if b then aunt phi psi else eunt phi psi),n) (t_uev x) ->
  ~ force M w psi.
Proof.
  intros x b phi psi n M w Hp HC Hprin HM HG HU.
  pose proof (prinform_ok (proj1 Hp)) as Hkind.
  pose proof (upward_ok (proj1 Hp)) as Hu.
  destruct x as [c fs xi|c bt fs xi|c bt fs xi|c1 c2 bt fs xi|cs fs xi];
    try discriminate; injection Hprin as E; subst xi.
  - destruct b; contradiction.
  - rewrite Hu in HU. exfalso. eapply beta_fulfil_until_absent; [|exact HU].
    exact (proper_uev_keys (@child_proper _ (proj2 Hp) c eq_refl)).
  - destruct b.
    + eapply covered_au_postpone_not_now; eauto.
    + eapply covered_eu_postpone_not_now; eauto.
  - change (bt = formula_beta_type (if b then aunt phi psi else eunt phi psi)) in HC.
    subst bt. exfalso.
    assert (Hnd : NoDup (map fst (t_uev c1))) by
      (apply proper_uev_keys; eapply child_proper; [exact (proj2 Hp)|now left]).
    destruct b; cbn [formula_beta_type proper_upward t_uev t_upse t_fseqt] in Hu, HU;
      rewrite Hu in HU; apply uev_min_source in HU;
      destruct HU as [k [m [Hkey _]]].
    all: eapply uev_excl_no_key; [exact Hnd|exact Hkey].
Qed.

Lemma nonprincipal_gamma_to_child : forall x c theta,
  proper x -> ~ t_isjump x -> is_child c x ->
  In theta (t_G x) -> t_prinform x <> Some theta -> In theta (t_G c).
Proof.
  intros x c theta Hp Hnj Hc HG Hne. pose proof (downward_ok Hp) as Hd.
  destruct x as [d fs xi|d bt fs xi|d bt fs xi|d1 d2 bt fs xi|ds fs xi];
    [| | | |exfalso; apply Hnj; exact I]; cbn [is_child t_prinform] in Hc, Hne.
  - subst c. unfold t_G. rewrite Hd. right. right. apply in_in_remove; [congruence|exact HG].
  - subst c. unfold t_G. rewrite Hd. right. apply in_in_remove; [congruence|exact HG].
  - subst c. unfold t_G. rewrite Hd. right. apply in_in_remove; [congruence|exact HG].
  - destruct Hd as [Hd1 Hd2]. destruct Hc as [->| ->]; unfold t_G;
      [rewrite Hd1|rewrite Hd2]; right; apply in_in_remove; [congruence|exact HG|congruence|exact HG].
Qed.

(** A present UEV for an until formula in Gamma really excludes immediate
    semantic fulfilment, not just syntactic membership of its right operand.
    This theorem uses the repaired reset in both unary and binary cases. *)
Theorem covered_until_uev_not_now : forall rt (b : bool) phi psi n M w,
  gproper rt -> beta_coverage rt -> kripke_complete M -> sat M w (t_G rt) ->
  In (if b then aunt phi psi else eunt phi psi) (t_G rt) ->
  In ((if b then aunt phi psi else eunt phi psi),n) (t_uev rt) ->
  ~ force M w psi.
Proof.
  intro rt. induction rt as [rt IH] using
    (well_founded_induction (well_founded_ltof ptree tree_size)).
  intros b phi psi n M w Hp HC HM HG Htheta HU Hpsi.
  assert (Hnj : ~ t_isjump rt).
  { intro Hj. pose proof (jump_only_atomic (proj1 Hp) Hj _ Htheta) as Hkind.
    destruct b; simpl in Hkind; tauto. }
  assert (Hother : t_prinform rt <> Some (if b then aunt phi psi else eunt phi psi) -> False).
  { intro Hne.
    destruct (@covered_nonjump_uev_step rt M w (if b then aunt phi psi else eunt phi psi) n
      (proj1 Hp) (HC rt desceq_refl) Hnj HM HG HU)
      as [c [k [Hc [HGc [HUc Hnk]]]]].
    assert (Hcr : c <=/ rt) by (eapply child_desceq; eauto using desceq_refl).
    eapply (IH c (child_lt_tree_size Hc) b phi psi k M w
      (@child_gproper rt Hp c Hc) (@beta_coverage_descendant rt c HC Hcr) HM HGc).
    - eapply nonprincipal_gamma_to_child; eauto. exact (proj1 Hp).
    - exact HUc.
    - exact Hpsi. }
  destruct (t_prinform rt) as [xi|] eqn:Hprin.
  - destruct (nnf_eqdec xi (if b then aunt phi psi else eunt phi psi)) as [E|Hne].
    + subst xi. exact (@covered_until_principal_not_now rt b phi psi n M w
        Hp (HC rt desceq_refl) Hprin HM HG HU Hpsi).
    + apply Hother. congruence.
  - apply Hother. congruence.
Qed.


Lemma proper_uev_eventuality : forall rt theta n,
  gproper rt -> In (theta,n) (t_uev rt) ->
  nnf_iseu theta = true \/ nnf_isau theta = true.
Proof.
  intro rt. induction rt as [rt IH] using
    (well_founded_induction (well_founded_ltof ptree tree_size)).
  intros theta n Hp HU. pose proof (upward_ok (proj1 Hp)) as Hu.
  destruct rt as [c fs xi|c bt fs xi|c bt fs xi|c1 c2 bt fs xi|cs fs xi].
  - apply (IH c (@child_lt_tree_size (talpha c fs xi) c eq_refl) theta n (@child_gproper _ Hp c eq_refl)).
    rewrite (proj1 Hu) in HU. exact HU.
  - apply (IH c (@child_lt_tree_size (tbeta1 c bt fs xi) c eq_refl) theta n (@child_gproper _ Hp c eq_refl)).
    rewrite Hu in HU. eapply beta_fulfil_pair_incl; exact HU.
  - apply (IH c (@child_lt_tree_size (tbeta2 c bt fs xi) c eq_refl) theta n (@child_gproper _ Hp c eq_refl)).
    now rewrite Hu in HU.
  - assert (Hc : is_child c1 (talt c1 c2 bt fs xi)) by now left.
    assert (Hkey : exists k, In (theta,k) (t_uev c1)).
    { destruct bt; simpl in Hu; rewrite Hu in HU; apply uev_min_source in HU;
        destruct HU as [a [b [Ha _]]]; exists a.
      - exact Ha.
      - eapply uev_excl_pair_incl; exact Ha.
      - eapply uev_excl_pair_incl; exact Ha. }
    destruct Hkey as [k Hkey].
    exact (IH c1 (child_lt_tree_size Hc) theta k (@child_gproper _ Hp c1 Hc) Hkey).
  - apply (proj1 (proj2 Hu)) in HU. unfold t_uev_jump in HU.
    apply in_app_or in HU. destruct HU as [HE|HA].
    + left. apply build_eu_value in HE. exact (proj1 HE).
    + right. apply build_au_value in HA. exact (proj1 HA).
Qed.

Corollary covered_eu_witness_decreases : forall rt phi psi n M w k,
  gproper rt -> beta_coverage rt -> kripke_complete M -> sat M w (t_G rt) ->
  In (eunt phi psi) (t_G rt) -> In (eunt phi psi,n) (t_uev rt) ->
  eu_witness_length M w phi psi k ->
  exists v j, k = S j /\ kseq M w v /\ eu_witness_length M v phi psi j.
Proof.
  intros rt phi psi n M w k Hp HC HM HG Htheta HU Hlen.
  apply eu_witness_decreases; [exact Hlen|].
  exact (@covered_until_uev_not_now rt false phi psi n M w Hp HC HM HG Htheta HU).
Qed.


(** Reachability through real edges carrying one fixed lower UEV bound.
    This records only finitely many already justified edges. A history return
    can reuse an earlier node without postulating a fulfilled successor. *)
Inductive uev_reachable (theta : nnf) (level : nat) (rt : ptree) : ptree -> Prop :=
| uev_reachable_root : uev_lower theta level (t_uev rt) ->
    uev_reachable theta level rt rt
| uev_reachable_child : forall x c,
    uev_reachable theta level rt x -> is_child c x ->
    uev_lower theta level (t_uev c) -> uev_reachable theta level rt c.

Lemma uev_reachable_desceq : forall theta level rt x,
  uev_reachable theta level rt x -> x <=/ rt.
Proof.
  intros theta level rt x H. induction H.
  - apply desceq_refl.
  - eapply child_desceq; eauto.
Qed.

Lemma uev_reachable_lower : forall theta level rt x,
  uev_reachable theta level rt x -> uev_lower theta level (t_uev x).
Proof. intros theta level rt x H. destruct H; assumption. Qed.

Lemma uev_reachable_history_target : forall theta rt H x G n,
  gproper rt -> history_levels_ok H ->
  t_H rt = (t_G rt,S (List.length H)) :: H ->
  uev_reachable theta (S (List.length H)) rt x ->
  In (G,n) (t_H x) -> S (List.length H) <= n ->
  exists y, uev_reachable theta (S (List.length H)) rt y /\
    x <=/ y /\ eqset (t_G y) G /\ List.length (t_H y) = n.
Proof.
  intros theta rt H x G n Hp HL Hroot Hr.
  induction Hr as [Hlow|x c Hr IH Hc Hlow]; intros Hin Hn.
  - rewrite Hroot in Hin. destruct Hin as [E|Hin].
    + injection E as EG En. subst G n. exists rt.
      split; [now constructor|]. split; [apply desceq_refl|].
      split; [apply eqset_refl|]. now rewrite Hroot.
    + pose proof (@history_level_le_length H G n HL Hin). lia.
  - pose proof (desceq_proper Hp (uev_reachable_desceq Hr)) as Hpx.
    destruct (@recursive_history_edge x c Hpx Hc) as [HH|HH]; rewrite HH in Hin.
    + destruct (IH Hin Hn) as [y [Hy [Hxy [HG Hlen]]]].
      exists y. split; [exact Hy|]. split; [eapply child_desceq; eauto|]. now split.
    + destruct Hin as [E|Hin].
      * injection E as EG En. subst G n. exists c.
        split; [eapply uev_reachable_child; eauto|]. split; [apply desceq_refl|].
        split; [apply eqset_refl|]. now rewrite HH.
      * destruct (IH Hin Hn) as [y [Hy [Hxy [HG Hlen]]]].
        exists y. split; [exact Hy|]. split; [eapply child_desceq; eauto|]. now split.
Qed.

Lemma uev_reachable_state : forall theta level rt x M w,
  gproper rt -> beta_coverage rt -> kripke_complete M ->
  uev_reachable theta level rt x -> sat M w (t_G x) ->
  exists z, uev_reachable theta level rt z /\ t_isjump z /\ sat M w (t_G z).
Proof.
  intros theta level rt x. induction x as [x IH] using
    (well_founded_induction (well_founded_ltof ptree tree_size)).
  intros M w Hp HC HM Hr HG.
  pose proof (desceq_proper Hp (uev_reachable_desceq Hr)) as Hpx.
  destruct (t_isstate_dec x) as [Hj|Hnj].
  - exists x. auto.
  - destruct (uev_reachable_lower Hr) as [n [HU Hln]].
    destruct (@covered_nonjump_uev_step x M w theta n Hpx
      (HC x (uev_reachable_desceq Hr)) Hnj HM HG (@uev_lookup_sound theta (t_uev x) n HU))
      as [c [k [Hc [HGc [HUc Hnk]]]]].
    apply (IH c (child_lt_tree_size Hc) M w Hp HC HM); [|exact HGc].
    eapply uev_reachable_child; [exact Hr|exact Hc|].
    exists k. split; [|lia]. apply uev_lookup_complete; [|exact HUc].
    apply proper_uev_keys. eapply desceq_proper; [exact Hp|].
    eapply child_desceq; [exact Hc|exact (uev_reachable_desceq Hr)].
Qed.

Lemma proper_jump_eu_key_value : forall cs fs xi phi psi n,
  proper (tjump cs fs xi) ->
  In (eunt phi psi,n) (t_uev (tjump cs fs xi)) ->
  jump_succ_value (fst fs) cs
    (get_blocked_jump (fst fs) (temporary_jump_child (fst fs)))
    (eunt phi psi) (eunt phi psi) = Some n.
Proof.
  intros cs fs xi phi psi n Hp HU.
  apply (proj1 (proj2 (upward_ok Hp))) in HU. unfold t_uev_jump in HU.
  apply in_app_or in HU. destruct HU as [HE|HA].
  - apply build_eu_value in HE. exact (proj2 HE).
  - apply build_au_value in HA. discriminate (proj1 HA).
Qed.


Lemma uev_reachable_eu_successor : forall rt H phi psi z,
  gproper rt -> history_levels_ok H ->
  t_H rt = (t_G rt,S (List.length H)) :: H ->
  uev_reachable (eunt phi psi) (S (List.length H)) rt z -> t_isjump z ->
  exists y, uev_reachable (eunt phi psi) (S (List.length H)) rt y /\
    eqset (t_G y) (eunt phi psi :: unanext (t_G z)) /\
    (is_child y z \/ z <=/ y).
Proof.
  intros rt H phi psi z Hp HL Hroot Hr Hj.
  pose proof (desceq_proper Hp (uev_reachable_desceq Hr)) as Hpz.
  destruct (uev_reachable_lower Hr) as [n [HU Hn]].
  destruct z as [c fs xi|c bt fs xi|c bt fs xi|c1 c2 bt fs xi|cs fs xi]; try contradiction.
  pose proof (@proper_jump_eu_key_value cs fs xi phi psi n Hpz
    (@uev_lookup_sound (eunt phi psi) (t_uev (tjump cs fs xi)) n HU)) as Hv.
  unfold jump_succ_value in Hv.
  destruct (blocked_lookup (eunt phi psi :: unanext (s_G (fst fs)))
    (get_blocked_jump (fst fs) (temporary_jump_child (fst fs)))) as [m|] eqn:HB.
  - inversion Hv; subst m.
    destruct (@blocked_lookup_sound _ _ _ HB) as [G [HG HE]].
    pose proof (@get_blocked_jump_in_history _ _ _ HG) as Hentry.
    destruct (@uev_reachable_history_target (eunt phi psi) rt H (tjump cs fs xi) G n
      Hp HL Hroot Hr Hentry Hn) as [y [Hy [Hzy [HyG Hlen]]]].
    exists y. split; [exact Hy|]. split.
    + eapply eqset_tran; [exact HyG|exact HE].
    + now right.
  - destruct (find_real_jump_child (eunt phi psi :: unanext (s_G (fst fs))) cs)
      as [y|] eqn:HY; [|discriminate].
    destruct (@find_real_jump_child_sound cs _ y HY) as [Hy HE].
    exists y. split.
    + eapply uev_reachable_child; [exact Hr|exact Hy|]. exists n. now split.
    + split; [exact HE|now left].
Qed.

Lemma eu_witness_force : forall M w phi psi k,
  eu_witness_length M w phi psi k -> force M w (eunt phi psi).
Proof.
  intros M w phi psi k [si [Hr [Hpsi Hphi]]]. exists si. split; [exact Hr|].
  exists k. now split.
Qed.

Theorem reachable_eu_witness_impossible : forall rt H phi psi,
  gproper rt -> beta_coverage rt -> history_levels_ok H ->
  t_H rt = (t_G rt,S (List.length H)) :: H ->
  forall k x M w,
    kripke_complete M ->
    uev_reachable (eunt phi psi) (S (List.length H)) rt x ->
    In (eunt phi psi) (t_G x) -> sat M w (t_G x) ->
    eu_witness_length M w phi psi k -> False.
Proof.
  intros rt H phi psi Hp HC HL Hroot.
  induction k as [|k IH]; intros x M w HM Hr Htheta HG Hlen.
  - destruct (uev_reachable_lower Hr) as [n [HU Hn]].
    assert (Hpx : gproper x).
    { split; [eapply desceq_proper; [exact Hp|exact (uev_reachable_desceq Hr)]|].
      intros y Hy. apply (proj2 Hp). eapply desc_desceq_desc; [exact Hy|exact (uev_reachable_desceq Hr)]. }
    pose proof (@covered_until_uev_not_now x false phi psi n M w Hpx
      (@beta_coverage_descendant rt x HC (uev_reachable_desceq Hr)) HM HG Htheta
      (@uev_lookup_sound (eunt phi psi) (t_uev x) n HU)) as Hno.
    destruct Hlen as [si [[H0 _] [Hpsi _]]]. rewrite H0 in Hpsi. contradiction.
  - destruct (@uev_reachable_state (eunt phi psi) (S (List.length H)) rt x M w
      Hp HC HM Hr HG) as [z [Hz [Hj HGz]]].
    destruct (@uev_reachable_eu_successor rt H phi psi z Hp HL Hroot Hz Hj)
      as [y [Hy [HE Hrelation]]].
    destruct Hlen as [si [[H0 Hsteps] [Hpsi Hphi]]].
    assert (Htail : eu_witness_length M (si 1) phi psi k).
    { exists (fun i => si (S i)). split.
      - split; [reflexivity|intro i; apply Hsteps].
      - split; [exact Hpsi|]. intros i Hi. apply Hphi. lia. }
    assert (Hstep : kseq M w (si 1)) by (rewrite <- H0; exact (Hsteps 0)).
    assert (HD : sat M (si 1) (eunt phi psi :: unanext (t_G z))).
    { intros eta [<-|Heta].
      - exact (eu_witness_force Htail).
      - eapply sat_anext; [exact Heta|exact HGz|exact Hstep]. }
    apply (IH y M (si 1) HM Hy).
    + apply (proj2 HE). now left.
    + intros eta Heta. apply HD. exact (proj1 HE eta Heta).
    + exact Htail.
Qed.

Theorem covered_eu_core_uev_bound : forall c H phi psi n,
  gproper c -> beta_coverage c -> history_levels_ok H ->
  t_H c = (t_G c,S (List.length H)) :: H ->
  satable (t_G c) -> In (eunt phi psi) (t_G c) ->
  In (eunt phi psi,n) (t_uev c) -> n <= List.length H.
Proof.
  intros c H phi psi n Hp HC HL Hroot [M [w [HM HG]]] Htheta HU.
  destruct (le_dec n (List.length H)); [assumption|]. exfalso.
  destruct (HG _ Htheta) as [si [Hpath [k [Hpsi Hphi]]]].
  eapply (@reachable_eu_witness_impossible c H phi psi Hp HC HL Hroot k c M w HM).
  - constructor. exists n. split; [|lia]. apply uev_lookup_complete; [exact (proper_uev_keys (proj1 Hp))|exact HU].
  - exact Htheta.
  - exact HG.
  - exists si. auto.
Qed.

(** A computable, sufficient reason for semantic closure. This test inspects
    an actual EU entry of an actual real child; it does not equate marking
    with unsatisfiability. AU-only marks remain pending. *)
Definition child_large_eu_uevb (level : nat) (c : ptree) : bool :=
  existsb (fun entry =>
    andb (nnf_iseu (fst entry))
      (if in_dec nnf_eqdec (fst entry) (t_G c)
       then Nat.ltb level (snd entry) else false)) (t_uev c).

Definition jump_eu_markb (s : doseqt) (cs : list ptree) : bool :=
  existsb (child_large_eu_uevb (List.length (s_H s))) cs.

Lemma child_large_eu_uevb_spec : forall level c,
  child_large_eu_uevb level c = true <->
  exists phi psi n, In (eunt phi psi) (t_G c) /\
    In (eunt phi psi,n) (t_uev c) /\ level < n.
Proof.
  intros level c. unfold child_large_eu_uevb. rewrite existsb_exists. split.
  - intros [[theta n] [HU HE]]. apply Bool.andb_true_iff in HE.
    destruct HE as [Hkind HE]. destruct theta; try discriminate.
    simpl in HE. destruct (in_dec nnf_eqdec (eunt theta1 theta2) (t_G c));
      [|discriminate]. apply Nat.ltb_lt in HE. exists theta1,theta2,n. auto.
  - intros [phi [psi [n [HG [HU Hn]]]]]. exists (eunt phi psi,n).
    split; [exact HU|]. simpl. destruct (in_dec nnf_eqdec (eunt phi psi) (t_G c));
      [now apply Nat.ltb_lt|contradiction].
Qed.

Theorem covered_large_eu_closes_parent : forall s cs,
  well_formed_seqt s -> map t_dose cs = jump_child s ->
  Forall gproper cs -> Forall beta_coverage cs ->
  jump_eu_markb s cs = true -> unsatable (s_G s).
Proof.
  intros s cs Hwf Hd Hp HC HE M w HM HG.
  unfold jump_eu_markb in HE. apply existsb_exists in HE.
  destruct HE as [c [Hc HE]]. apply child_large_eu_uevb_spec in HE.
  destruct HE as [phi [psi [n [Htheta [HU Hn]]]]].
  assert (Hcandidate : In (t_dose c) (jump_child s)) by
    (rewrite <- Hd; apply in_map; exact Hc).
  destruct (sat_jump_child HM HG Hcandidate) as [v [Hstep HGc]].
  rewrite Forall_forall in Hp, HC.
  pose proof (@covered_eu_core_uev_bound c (s_H s) phi psi n (Hp c Hc) (HC c Hc)
    (wf_history_levels Hwf)
    (@temporary_jump_child_history_shape s (t_dose c)
      (@jump_child_In_temporary s (t_dose c) Hcandidate))
    (ex_intro _ M (ex_intro _ v (conj HM HGc))) Htheta HU). lia.
Qed.

Definition covered_jump_rule_eu s xi
  (Hwf : well_formed_seqt s) (Hsc : state_conditions s)
  (Hxi : nnf_isjump xi) (Hin : In xi (s_G s))
  (results : covered_child_results (jump_child s)) :
  covered_status s + covered_marked_jump s xi.
Proof.
  destruct (@covered_jump_rule s xi Hwf Hsc Hxi Hin results) as [r|[m HC]].
  - exact (inl r).
  - destruct (Bool.bool_dec (jump_eu_markb s (@marked_children s xi m)) true) as [HE|HE].
    + left. apply covered_closed.
      exact (@covered_large_eu_closes_parent s (@marked_children s xi m) Hwf
        (marked_sequents m) (marked_children_proper m) HC HE).
    + right. exists m. exact HC.
Defined.

Theorem covered_jump_rule_eu_pending_has_no_large_eu : forall s xi Hwf Hsc Hxi Hin results r,
  @covered_jump_rule_eu s xi Hwf Hsc Hxi Hin results = inr r ->
  jump_eu_markb s (@marked_children s xi (proj1_sig r)) = false.
Proof.
  intros s xi Hwf Hsc Hxi Hin results r. unfold covered_jump_rule_eu.
  destruct (@covered_jump_rule s xi Hwf Hsc Hxi Hin results) as [q|[m HC]];
    [discriminate|].
  destruct (Bool.bool_dec (jump_eu_markb s (@marked_children s xi m)) true) as [HE|HE];
    [discriminate|]. intro E. inversion E; subst r. simpl.
  destruct (jump_eu_markb s (@marked_children s xi m)); congruence.
Qed.

(** AU takes a maximum, so its live entry identifies at least one real or
    blocked successor. The two cases must both be retained. *)
Lemma option_max_source : forall a b n,
  option_max a b = Some n -> a = Some n \/ b = Some n.
Proof.
  intros [a|] [b|] n H; simpl in H; try discriminate; try (inversion H; auto; fail).
  inversion H; subst n. destruct (le_dec a b).
  - right. now rewrite Nat.max_r.
  - left. rewrite Nat.max_l; [reflexivity|lia].
Qed.

Lemma real_children_max_source : forall cs theta n,
  real_children_max theta cs = Some n ->
  exists c, In c cs /\ uev_lookup theta (t_uev c) = Some n.
Proof.
  induction cs as [|c cs IH]; intros theta n H; [discriminate|].
  apply option_max_source in H. destruct H as [H|H].
  - exists c. split; [now left|exact H].
  - destruct (IH theta n H) as [d [Hd Hu]]. exists d. split; [now right|exact Hu].
Qed.

Lemma blocked_children_max_source : forall blocked n,
  blocked_children_max blocked = Some n -> exists G, In (G,n) blocked.
Proof.
  induction blocked as [|[G m] blocked IH]; intros n H; [discriminate|].
  change (option_max (Some m) (blocked_children_max blocked) = Some n) in H.
  apply option_max_source in H. destruct H as [H|H].
  - inversion H; subst n. exists G. now left.
  - destruct (IH n H) as [D HD]. exists D. now right.
Qed.

Lemma build_au_key_in : forall phis cs blocked theta n,
  In (theta,n) (build_jump_au cs blocked phis) -> In theta phis.
Proof.
  induction phis as [|phi phis IH]; intros cs blocked theta n H; [contradiction|].
  cbn [build_jump_au] in H.
  destruct (nnf_isau phi); [|right; eapply IH; eauto].
  destruct (jump_au_value cs blocked phi); [|right; eapply IH; eauto].
  destruct H as [E|H]; [inversion E; now left|right; eapply IH; eauto].
Qed.

Lemma proper_jump_au_key_value : forall cs fs xi phi psi n,
  proper (tjump cs fs xi) -> In (aunt phi psi,n) (t_uev (tjump cs fs xi)) ->
  In (aunt phi psi) (unanext (s_G (fst fs))) /\
  jump_au_value cs (get_blocked_jump (fst fs) (temporary_jump_child (fst fs)))
    (aunt phi psi) = Some n.
Proof.
  intros cs fs xi phi psi n Hp HU.
  apply (proj1 (proj2 (upward_ok Hp))) in HU. unfold t_uev_jump in HU.
  apply in_app_or in HU. destruct HU as [HE|HA].
  - apply build_eu_value in HE. discriminate (proj1 HE).
  - split; [eapply build_au_key_in; exact HA|].
    apply build_au_value in HA. exact (proj2 HA).
Qed.

Lemma get_blocked_jump_candidate : forall s candidates G n,
  In (G,n) (get_blocked_jump s candidates) ->
  exists child, In child candidates /\ eqset G (s_G child).
Proof.
  intros s candidates. induction candidates as [|c cs IH]; intros G n H; [contradiction|].
  simpl in H. destruct (get_blocker_G (s_G c) s) as [[h [Hh HE]]|Hnone].
  - simpl in H. destruct H as [E|H].
    + subst h. exists c. split; [now left|exact HE].
    + destruct (IH G n H) as [d [Hd HE']]. exists d. split; [now right|exact HE'].
  - destruct (IH G n H) as [d [Hd HE]]. exists d. split; [now right|exact HE].
Qed.

Lemma temporary_jump_child_ax : forall s c theta,
  In c (temporary_jump_child s) -> In theta (unanext (s_G s)) -> In theta (s_G c).
Proof.
  intros s c theta Hc Htheta. unfold temporary_jump_child in Hc.
  destruct (unenext (s_G s)) as [|xi L].
  - destruct Hc as [<-|Hc]; [exact Htheta|contradiction].
  - apply in_map_iff in Hc. destruct Hc as [eta [<- Heta]]. now right.
Qed.

Lemma sat_temporary_jump_child : forall M w s c,
  kripke_complete M -> sat M w (s_G s) -> In c (temporary_jump_child s) ->
  exists v, kseq M w v /\ sat M v (s_G c).
Proof.
  intros M w s c HM HG Hc. unfold temporary_jump_child in Hc.
  destruct (unenext (s_G s)) as [|xi L] eqn:HE.
  - destruct Hc as [<-|Hc]; [|contradiction].
    destruct (seriality HM w) as [v Hstep]. exists v. split; [exact Hstep|].
    intros theta Htheta. eapply sat_anext; eauto.
  - apply in_map_iff in Hc. destruct Hc as [eta [<- Heta]].
    assert (Hin : In eta (unenext (s_G s))) by (rewrite HE; exact Heta).
    destruct (sat_enext eta Hin HG) as [v [Hstep Hforce]].
    exists v. split; [exact Hstep|]. intros theta [<-|Htheta]; [exact Hforce|].
    eapply sat_anext; eauto.
Qed.

Lemma uev_reachable_au_successor : forall rt H phi psi z M w,
  gproper rt -> history_levels_ok H ->
  t_H rt = (t_G rt,S (List.length H)) :: H ->
  uev_reachable (aunt phi psi) (S (List.length H)) rt z -> t_isjump z ->
  kripke_complete M -> sat M w (t_G z) ->
  exists y v, uev_reachable (aunt phi psi) (S (List.length H)) rt y /\
    kseq M w v /\ sat M v (t_G y) /\ In (aunt phi psi) (t_G y) /\
    (is_child y z \/ z <=/ y).
Proof.
  intros rt H phi psi z M w Hp HL Hroot Hr Hj HM HG.
  pose proof (desceq_proper Hp (uev_reachable_desceq Hr)) as Hpz.
  destruct (uev_reachable_lower Hr) as [n [HU Hn]].
  destruct z as [c fs xi|c bt fs xi|c bt fs xi|c1 c2 bt fs xi|cs fs xi]; try contradiction.
  destruct (@proper_jump_au_key_value cs fs xi phi psi n Hpz
    (@uev_lookup_sound (aunt phi psi) _ n HU)) as [Htheta Hv].
  apply option_max_source in Hv. destruct Hv as [Hrmax|Hbmax].
  - destruct (@real_children_max_source cs (aunt phi psi) n Hrmax) as [y [Hy Hyu]].
    assert (Hcandidate : In (t_dose y) (jump_child (fst fs))).
    { rewrite <- (downward_ok Hpz). apply in_map. exact Hy. }
    destruct (sat_jump_child HM HG Hcandidate) as [v [Hstep HGv]].
    exists y,v. split.
    + eapply uev_reachable_child; [exact Hr|exact Hy|]. exists n. auto.
    + split; [exact Hstep|]. split; [exact HGv|]. split; [|now left].
      eapply temporary_jump_child_ax; [eapply jump_child_In_temporary; exact Hcandidate|exact Htheta].
  - destruct (@blocked_children_max_source _ _ Hbmax) as [G HGblock].
    destruct (@get_blocked_jump_candidate _ _ _ _ HGblock) as [candidate [Hcandidate HE]].
    destruct (@uev_reachable_history_target (aunt phi psi) rt H (tjump cs fs xi) G n
      Hp HL Hroot Hr (@get_blocked_jump_in_history _ _ _ HGblock) Hn)
      as [y [Hy [Hzy [HyG Hylevel]]]].
    destruct (@sat_temporary_jump_child M w (fst fs) candidate HM HG Hcandidate)
      as [v [Hstep HGv]].
    assert (HEy : eqset (t_G y) (s_G candidate)) by (eapply eqset_tran; eauto).
    exists y,v. split; [exact Hy|]. split; [exact Hstep|]. split.
    + intros eta Heta. apply HGv. exact (proj1 HEy eta Heta).
    + split; [|now right]. apply (proj2 HEy).
      eapply temporary_jump_child_ax; [exact Hcandidate|exact Htheta].
Qed.

Definition au_live (rt : ptree) (H : list (list nnf * nat))
  (phi psi : nnf) (M : kripke) (w : world M) : Prop :=
  exists x, uev_reachable (aunt phi psi) (S (List.length H)) rt x /\
    In (aunt phi psi) (t_G x) /\ sat M w (t_G x).

Lemma au_live_not_now : forall rt H phi psi M w,
  gproper rt -> beta_coverage rt -> kripke_complete M ->
  au_live rt H phi psi M w -> ~ force M w psi.
Proof.
  intros rt H phi psi M w Hp HC HM [x [Hr [Htheta HG]]].
  destruct (uev_reachable_lower Hr) as [n [HU Hn]].
  assert (Hpx : gproper x).
  { split; [eapply desceq_proper; eauto using uev_reachable_desceq|].
    eapply desceq_dproper; [exact (proj2 Hp)|exact (uev_reachable_desceq Hr)]. }
  exact (@covered_until_uev_not_now x true phi psi n M w Hpx
    (@beta_coverage_descendant rt x HC (uev_reachable_desceq Hr)) HM HG Htheta
    (@uev_lookup_sound (aunt phi psi) _ _ HU)).
Qed.

Theorem au_live_successor : forall rt H phi psi M w,
  gproper rt -> beta_coverage rt -> history_levels_ok H ->
  t_H rt = (t_G rt,S (List.length H)) :: H -> kripke_complete M ->
  au_live rt H phi psi M w ->
  exists v, kseq M w v /\ au_live rt H phi psi M v.
Proof.
  intros rt H phi psi M w Hp HC HL Hroot HM [x [Hr [Htheta HG]]].
  destruct (@uev_reachable_state (aunt phi psi) (S (List.length H)) rt x M w
    Hp HC HM Hr HG) as [z [Hz [Hj HGz]]].
  destruct (@uev_reachable_au_successor rt H phi psi z M w Hp HL Hroot Hz Hj HM HGz)
    as [y [v [Hy [Hstep [HGy [Hthetay Hrelation]]]]]].
  exists v. split; [exact Hstep|]. exists y. auto.
Qed.

(** Every finite prefix can be built without selecting infinitely many
    existential successors. This does not assert an infinite bad path. *)
Theorem au_live_finite_prefix : forall rt H phi psi M,
  gproper rt -> beta_coverage rt -> history_levels_ok H ->
  t_H rt = (t_G rt,S (List.length H)) :: H -> kripke_complete M ->
  forall n w, au_live rt H phi psi M w ->
  exists si, path_reachable si w /\ forall i, i <= n -> au_live rt H phi psi M (si i).
Proof.
  intros rt H phi psi M Hp HC HL Hroot HM n. induction n as [|n IH]; intros w Hw.
  - destruct (HM w) as [si [H0 Hsteps]]. exists si. split; [now split|].
    intros i Hi. assert (i = 0) by lia. subst i. now rewrite H0.
  - destruct (@au_live_successor rt H phi psi M w Hp HC HL Hroot HM Hw)
      as [v [Hstep Hv]].
    destruct (IH v Hv) as [si [[H0 Hsteps] Hlive]].
    exists (fun i => match i with 0 => w | S j => si j end). split.
    + split; [reflexivity|]. intros [|i]; simpl; [now rewrite H0|apply Hsteps].
    + intros [|i] Hi; simpl; [exact Hw|apply Hlive; lia].
Qed.

Theorem au_live_infinite_path_impossible : forall rt H phi psi M w si,
  gproper rt -> beta_coverage rt -> kripke_complete M ->
  au_live rt H phi psi M w -> path_reachable si w ->
  (forall i, au_live rt H phi psi M (si i)) -> False.
Proof.
  intros rt H phi psi M w si Hp HC HM [x [Hr [Htheta HG]]] Hpath Hall.
  destruct (HG _ Htheta si Hpath) as [k [Hpsi Hphi]].
  exact (@au_live_not_now rt H phi psi M (si k) Hp HC HM (Hall k) Hpsi).
Qed.

(** Regression B also remains Open through the rule with proved EU closure. *)
Theorem covered_loop_rule_eu_returns_open : exists i,
  @covered_jump_rule_eu covered_loop_parent (enext postponed_event)
    covered_loop_parent_wf covered_loop_parent_sc I (or_introl eq_refl)
    covered_loop_results = inl (covered_open i).
Proof.
  destruct covered_loop_rule_returns_open as [i Hi]. exists i.
  unfold covered_jump_rule_eu. now rewrite Hi.
Qed.

Theorem covered_pending_without_eu_has_large_au : forall s xi
  (r : covered_marked_jump s xi),
  jump_eu_markb s (@marked_children s xi (proj1_sig r)) = false ->
  exists c phi psi n,
    In c (@marked_children s xi (proj1_sig r)) /\
    In (aunt phi psi) (t_G c) /\ In (aunt phi psi,n) (t_uev c) /\
    List.length (s_H s) < n.
Proof.
  intros s xi [[cs Hd Hp HF Hmark] HC] HE. simpl in HE, HC |- *.
  pose proof (proj1 (@jump_markb_spec s cs df_upseqt xi) Hmark) as Hmarked.
  rewrite Forall_forall in Hp.
  destruct Hmarked as [Hchild|Hlarge].
  - apply existsb_exists in Hchild. destruct Hchild as [c [Hc Hm]].
    pose proof (mrk_all_false (proj1 (Hp c Hc))). congruence.
  - destruct Hlarge as [c [theta [n [Hc [HG [HU Hn]]]]]].
    destruct (@proper_uev_eventuality c theta n (Hp c Hc) HU) as [Hkind|Hkind].
    + destruct theta; try discriminate. exfalso.
      assert (HE' : jump_eu_markb s cs = true).
      { unfold jump_eu_markb. apply existsb_exists. exists c. split; [exact Hc|].
        apply child_large_eu_uevb_spec. exists theta1,theta2,n. auto. }
      congruence.
    + destruct theta; try discriminate. exists c,theta1,theta2,n. auto.
Qed.

(** The remaining obligation is now specifically AU:

    forall c H phi psi n,
      gproper c -> beta_coverage c -> history_levels_ok H ->
      t_H c = (t_G c,S (List.length H)) :: H ->
      satable (t_G c) -> In (aunt phi psi) (t_G c) ->
      In (aunt phi psi,n) (t_uev c) -> n <= List.length H.

    EU is proved by covered_eu_core_uev_bound and consumed by
    covered_jump_rule_eu. A pending result has a large AU entry by
    covered_pending_without_eu_has_large_au.

    For AU, au_live_successor and au_live_finite_prefix are proved. An
    unfinished route would require the following *specialized* path lemma:

    gproper rt -> beta_coverage rt -> history_levels_ok H ->
    t_H rt = (t_G rt,S (List.length H)) :: H -> kripke_complete M ->
    au_live rt H phi psi M w ->
    exists si, path_reachable si w /\
      forall i, au_live rt H phi psi M (si i).

    Together with au_live_infinite_path_impossible this would close AU.
    It has not been assumed, nor has dependent choice been imported.
    Finite prefixes alone do not establish it on arbitrary Kripke worlds.
    The finite-world case is proved below by au_live_finite_model_path and
    covered_au_core_uev_bound_finite. Neither an arbitrary-model path lifting
    result nor a finite-model property is assumed; general AU closure is
    still requires a proof term. The final equivalence theorems below show
    that this general semantic bound and covered marked closure are each
    equivalent to functional dependent choice, even with a concrete legal
    recursive core and a well-formed marked temporal parent. *)

(** State-level Jump does not need a next formula as a principal. In
    particular literal-only and empty states still have serial successors. *)
Definition covered_state_jump_open s cs
  (Hwf : well_formed_seqt s) (Hsc : state_conditions s)
  (Hd : map t_dose cs = jump_child s) (Hp : Forall gproper cs)
  (HF : forall c, In c cs -> local_filler c) (HC : Forall beta_coverage cs)
  (Hm : jump_markb s cs = false) : covered_open_info s.
Proof.
  assert (Hproper : gproper (jump_node s cs df_nnf)).
  { apply gproper_parent.
    - now apply jump_node_proper_state.
    - intros c Hc. rewrite Forall_forall in Hp. now apply Hp. }
  exists (existT _ (jump_node s cs df_nnf)
    (exist _ (@local_filler_jump s cs df_nnf Hwf Hd Hp HF) (conj Hproper eq_refl))).
  simpl. now apply beta_coverage_jump.
Defined.

Definition au_pending_jump s :=
  {r : covered_marked_jump s df_nnf |
    jump_eu_markb s (@marked_children s df_nnf (proj1_sig r)) = false}.

Definition covered_state_jump_rule s
  (Hwf : well_formed_seqt s) (Hsc : state_conditions s)
  (results : covered_child_results (jump_child s)) :
  covered_status s + au_pending_jump s.
Proof.
  destruct (covered_aggregate_children results) as [cs|[bad [Hb Hu]]].
  - destruct (Bool.bool_dec (jump_markb s (covered_collected_nodes cs)) true) as [Hm|Hm].
    + destruct (Bool.bool_dec (jump_eu_markb s (covered_collected_nodes cs)) true) as [HE|HE].
      * left. apply covered_closed.
        exact (@covered_large_eu_closes_parent s (covered_collected_nodes cs) Hwf
          (covered_collected_sequents cs) (covered_collected_proper cs)
          (covered_collected_coverage cs) HE).
      * right. unshelve eexists.
        -- exists {| marked_children := covered_collected_nodes cs;
             marked_sequents := covered_collected_sequents cs;
             marked_children_proper := covered_collected_proper cs;
             marked_children_fillers := covered_collected_fillers cs;
             marked_computed := Hm |}. exact (covered_collected_coverage cs).
        -- simpl. destruct (jump_eu_markb s (covered_collected_nodes cs)); congruence.
    + left. apply covered_open. refine (@covered_state_jump_open s _ Hwf Hsc
        (covered_collected_sequents cs) (covered_collected_proper cs)
        (covered_collected_fillers cs) (covered_collected_coverage cs) _).
      destruct (jump_markb s (covered_collected_nodes cs)); congruence.
  - left. apply covered_closed. exact (@closed_real_child_closes_parent s bad Hb Hu).
Defined.

Theorem au_pending_jump_has_large_au : forall s (r : au_pending_jump s),
  exists c phi psi n,
    In c (@marked_children s df_nnf (proj1_sig (proj1_sig r))) /\
    In (aunt phi psi) (t_G c) /\ In (aunt phi psi,n) (t_uev c) /\
    List.length (s_H s) < n.
Proof.
  intros s [r HE]. exact (@covered_pending_without_eu_has_large_au s df_nnf r HE).
Qed.

(** Finite semantic models admit a global live-successor strategy using only
    finite choices. This is an additional verified case of AU closure, not a
    replacement for unsatable, which quantifies over arbitrary models. *)
Lemma finite_live_strategy : forall (A : Type)
  (eqdec : forall x y : A, {x = y} + {x <> y})
  (R : A -> A -> Prop) (P : A -> Prop) (xs : list A),
  (forall x, P x -> exists y, R x y /\ P y) ->
  exists next : A -> A, forall x, In x xs -> P x -> R x (next x) /\ P (next x).
Proof.
  intros A eqdec R P xs Hstep. induction xs as [|a xs IH].
  - exists (fun x => x). intros x H. contradiction.
  - destruct IH as [next Hnext]. destruct (Classical_Prop.classic (P a)) as [Ha|Ha].
    + destruct (Hstep a Ha) as [b [Hab Hb]].
      exists (fun x => if eqdec x a then b else next x).
      intros x Hx HP. destruct (eqdec x a) as [->|Hne]; [now split|].
      apply Hnext; [destruct Hx as [E|Hx]; [congruence|exact Hx]|exact HP].
    + exists next. intros x Hx HP. apply Hnext; [|exact HP].
      destruct Hx as [<-|Hx]; [contradiction|exact Hx].
Qed.

Fixpoint iterate_world {A : Type} (next : A -> A) (w : A) (n : nat) : A :=
  match n with 0 => w | S k => next (iterate_world next w k) end.

Theorem au_live_finite_model_path : forall rt H phi psi M
  (eqdec : forall x y : world M, {x = y} + {x <> y})
  (worlds : list (world M)),
  (forall w, In w worlds) ->
  gproper rt -> beta_coverage rt -> history_levels_ok H ->
  t_H rt = (t_G rt,S (List.length H)) :: H -> kripke_complete M ->
  forall w, au_live rt H phi psi M w ->
  exists si, path_reachable si w /\ forall i, au_live rt H phi psi M (si i).
Proof.
  intros rt H phi psi M eqdec worlds Hall Hp HC HL Hroot HM w Hw.
  destruct (@finite_live_strategy (world M) eqdec (kseq M)
    (au_live rt H phi psi M) worlds
    (fun v Hv => @au_live_successor rt H phi psi M v Hp HC HL Hroot HM Hv))
    as [next Hnext].
  assert (Hlive : forall n, au_live rt H phi psi M (iterate_world next w n)).
  { intro n. induction n as [|n IH]; [exact Hw|]. simpl.
    exact (proj2 (Hnext _ (Hall _) IH)). }
  exists (iterate_world next w). split; [|exact Hlive].
  split; [reflexivity|]. intro n. simpl. exact (proj1 (Hnext _ (Hall _) (Hlive n))).
Qed.

Theorem covered_au_core_uev_bound_finite : forall c H phi psi n M
  (eqdec : forall x y : world M, {x = y} + {x <> y})
  (worlds : list (world M)) w,
  (forall v, In v worlds) ->
  gproper c -> beta_coverage c -> history_levels_ok H ->
  t_H c = (t_G c,S (List.length H)) :: H ->
  kripke_complete M -> sat M w (t_G c) ->
  In (aunt phi psi) (t_G c) -> In (aunt phi psi,n) (t_uev c) ->
  n <= List.length H.
Proof.
  intros c H phi psi n M eqdec worlds w Hall Hp HC HL Hroot HM HG Htheta HU.
  destruct (le_dec n (List.length H)); [assumption|]. exfalso.
  assert (Hlive : au_live c H phi psi M w).
  { exists c. split.
    - constructor. exists n. split; [|lia].
      apply uev_lookup_complete; [exact (proper_uev_keys (proj1 Hp))|exact HU].
    - now split. }
  destruct (@au_live_finite_model_path c H phi psi M eqdec worlds Hall Hp HC HL Hroot HM w Hlive)
    as [si [Hpath Hlivepath]].
  exact (@au_live_infinite_path_impossible c H phi psi M w si Hp HC HM Hlive Hpath Hlivepath).
Qed.

Theorem covered_core_uev_bound_finite : forall c H theta n M
  (eqdec : forall x y : world M, {x = y} + {x <> y})
  (worlds : list (world M)) w,
  (forall v, In v worlds) ->
  gproper c -> beta_coverage c -> history_levels_ok H ->
  t_H c = (t_G c,S (List.length H)) :: H ->
  kripke_complete M -> sat M w (t_G c) ->
  In theta (t_G c) -> In (theta,n) (t_uev c) -> n <= List.length H.
Proof.
  intros c H theta n M eqdec worlds w Hall Hp HC HL Hroot HM HG Htheta HU.
  destruct (@proper_uev_eventuality c theta n Hp HU) as [HE|HA].
  - destruct theta; try discriminate.
    eapply covered_eu_core_uev_bound; [exact Hp|exact HC|exact HL|exact Hroot| |exact Htheta|exact HU].
    exists M,w. now split.
  - destruct theta; try discriminate.
    exact (@covered_au_core_uev_bound_finite c H theta1 theta2 n M eqdec worlds w
      Hall Hp HC HL Hroot HM HG Htheta HU).
Qed.

Theorem covered_marked_no_finite_model : forall s xi (r : covered_marked_jump s xi),
  well_formed_seqt s -> forall M
    (eqdec : forall x y : world M, {x = y} + {x <> y})
    (worlds : list (world M)),
  (forall w, In w worlds) -> forall w, kripke_complete M -> ~ sat M w (s_G s).
Proof.
  intros s xi r Hwf M eqdec worlds Hall w HM HG.
  destruct (@covered_marked_satisfying_core s xi r M w Hwf HM HG)
    as [c [v [theta [n [Hc [Hstep [HGc [Htheta [HU [Hn [Hhistory Hwfchild]]]]]]]]]]].
  pose proof (marked_children_proper (proj1_sig r)) as Hp.
  pose proof (proj2_sig r) as HC. rewrite Forall_forall in Hp, HC.
  pose proof (@covered_core_uev_bound_finite c (s_H s) theta n M eqdec worlds v Hall
    (Hp c Hc) (HC c Hc) (wf_history_levels Hwf) Hhistory HM HGc Htheta HU).
  lia.
Qed.

(** Widmann (2010), Theorem 2.14, Case 3 (printed pp. 80--81).
    uev_reachable records the path down the original real subtree, retaining
    the high AU value at every visited node. This extra information is what
    permits a blocked successor to return to a live ancestor of the state.
    The context assumptions below apply to the child root, never to the
    marked parent. No new semantic or choice assumption is used in the walk. *)
Definition au_bad (rt : ptree) (H : list (list nnf * nat)) (phi psi : nnf)
  (M : kripke) (x : ptree) (w : world M) : Prop :=
  uev_reachable (aunt phi psi) (S (List.length H)) rt x /\
  In (aunt phi psi) (t_G x) /\ sat M w (t_G x).

Lemma au_bad_live : forall rt H phi psi M x w,
  au_bad rt H phi psi M x w -> au_live rt H phi psi M w.
Proof. intros rt H phi psi M x w Hb. now exists x. Qed.

Lemma au_bad_structure : forall rt H phi psi M x w,
  gproper rt -> beta_coverage rt -> au_bad rt H phi psi M x w ->
  x <=/ rt /\ gproper x /\ beta_coverage x /\
  exists n, In (aunt phi psi,n) (t_uev x) /\ List.length H < n.
Proof.
  intros rt H phi psi M x w Hp HC [Hr [Htheta HG]].
  pose proof (uev_reachable_desceq Hr) as Hxr.
  split; [exact Hxr|]. split.
  - split; [exact (desceq_proper Hp Hxr)|].
    exact (desceq_dproper (proj2 Hp) Hxr).
  - split; [exact (@beta_coverage_descendant rt x HC Hxr)|].
    destruct (uev_reachable_lower Hr) as [n [HU Hn]]. exists n. split; [|lia].
    exact (@uev_lookup_sound (aunt phi psi) _ _ HU).
Qed.

Theorem au_bad_traverse_to_state : forall rt H phi psi M x w,
  gproper rt -> beta_coverage rt -> kripke_complete M ->
  au_bad rt H phi psi M x w ->
  exists z n,
    uev_reachable (aunt phi psi) (S (List.length H)) rt z /\
    t_isjump z /\ sat M w (t_G z) /\
    In (aunt phi psi,n) (t_uev z) /\ List.length H < n /\
    In (anext (aunt phi psi)) (t_G z) /\ ~ force M w psi.
Proof.
  intros rt H phi psi M x w Hp HC HM Hb.
  pose proof (@au_live_not_now rt H phi psi M w Hp HC HM (au_bad_live Hb)) as Hno.
  destruct Hb as [Hr [Htheta HG]].
  destruct (@uev_reachable_state (aunt phi psi) (S (List.length H)) rt x M w
    Hp HC HM Hr HG) as [z [Hz [Hj HGz]]].
  destruct (uev_reachable_lower Hz) as [n [HU Hn]].
  pose proof (@uev_lookup_sound (aunt phi psi) _ _ HU) as Hin.
  assert (Hnext : In (anext (aunt phi psi)) (t_G z)).
  { pose proof (desceq_proper Hp (uev_reachable_desceq Hz)) as Hpz.
    destruct z as [c fs xi|c bt fs xi|c bt fs xi|c1 c2 bt fs xi|cs fs xi]; try contradiction.
    apply in_unanext_in_anext.
    exact (proj1 (@proper_jump_au_key_value cs fs xi phi psi n Hpz Hin)). }
  exists z,n. split; [exact Hz|]. split; [exact Hj|]. split; [exact HGz|].
  split; [exact Hin|]. split; [lia|]. now split.
Qed.

Theorem au_bad_step : forall rt H phi psi M x w,
  gproper rt -> beta_coverage rt -> history_levels_ok H ->
  t_H rt = (t_G rt,S (List.length H)) :: H -> kripke_complete M ->
  au_bad rt H phi psi M x w ->
  ~ force M w psi /\ exists y v,
    kseq M w v /\ au_bad rt H phi psi M y v /\
    exists z, t_isjump z /\ z <=/ rt /\ sat M w (t_G z) /\
      (is_child y z \/ z <=/ y).
Proof.
  intros rt H phi psi M x w Hp HC HL Hroot HM Hb.
  destruct (@au_bad_traverse_to_state rt H phi psi M x w Hp HC HM Hb)
    as [z [n [Hz [Hj [HGz [HU [Hn [Hnext Hno]]]]]]]].
  split; [exact Hno|].
  destruct (@uev_reachable_au_successor rt H phi psi z M w Hp HL Hroot Hz Hj HM HGz)
    as [y [v [Hy [Hstep [HGy [Hthetay Hrel]]]]]].
  exists y,v. split; [exact Hstep|]. split.
  - split; [exact Hy|]. now split.
  - exists z. split; [exact Hj|]. split; [exact (uev_reachable_desceq Hz)|]. now split.
Qed.

(** Unlike the thesis's presentation via EX chi, the implementation also has
    a serial candidate when there is no EX. This case uses kripke_complete. *)
Lemma au_serial_candidate_step : forall M w s c phi psi,
  kripke_complete M -> sat M w (s_G s) -> unenext (s_G s) = [] ->
  In c (temporary_jump_child s) -> In (anext (aunt phi psi)) (s_G s) ->
  exists v, kseq M w v /\ sat M v (s_G c) /\ In (aunt phi psi) (s_G c).
Proof.
  intros M w s c phi psi HM HG HE Hc Hnext.
  destruct (@sat_temporary_jump_child M w s c HM HG Hc) as [v [Hstep HGv]].
  exists v. split; [exact Hstep|]. split; [exact HGv|].
  eapply temporary_jump_child_ax; [exact Hc|now apply in_anext_in_unanext].
Qed.

(** This is a proposition describing the remaining *generic* path principle,
    not an axiom or an installed hypothesis. Its equivalence below shows why
    kripke_complete alone does not supply the missing sequence of choices. *)
Definition subset_path_lifting : Prop :=
  forall (M : kripke) (P : world M -> Prop) w,
    kripke_complete M -> P w ->
    (forall v, P v -> exists u, kseq M v u /\ P u) ->
    exists si, path_reachable si w /\ forall i, P (si i).

Lemma dependent_choice_gives_subset_paths :
  (forall A : Type, FunctionalDependentChoice_on A) -> subset_path_lifting.
Proof.
  intros DC M P w HM Hw Hstep.
  set (A := {v : world M | P v}).
  set (R := fun x y : A => kseq M (proj1_sig x) (proj1_sig y)).
  assert (HR : forall x : A, exists y : A, R x y).
  { intros [v Hv]. destruct (Hstep v Hv) as [u [Hvu Hu]].
    exists (exist _ u Hu). exact Hvu. }
  destruct (DC A R HR (exist _ w Hw)) as [f [H0 Hnext]].
  exists (fun i => proj1_sig (f i)). split.
  - split; [now rewrite H0|exact Hnext].
  - intro i. exact (proj2_sig (f i)).
Qed.

(** Adding an escape sink makes any relation into a complete Kripke frame.
    Hence completeness of the ambient frame does not trivialize choice
    inside a serial subset. *)
Definition escape_frame (A : Type) (R : A -> A -> Prop) : kripke :=
  {| world := option A;
     kseq := fun x y => match x,y with
       | Some a, Some b => R a b
       | _, None => True
       | None, Some _ => False
       end;
     val := fun _ _ => False |}.

Lemma escape_frame_complete : forall A R, kripke_complete (@escape_frame A R).
Proof.
  intros A R w. exists (fun i => match i with 0 => w | S _ => None end).
  split; [reflexivity|]. intros [|i]; simpl; [destruct w; exact I|exact I].
Qed.

Lemma subset_paths_give_dependent_choice :
  subset_path_lifting -> forall A : Type, FunctionalDependentChoice_on A.
Proof.
  intros LP A R Hstep a0.
  set (M := escape_frame R).
  set (P := fun w : world M => exists a, w = Some a).
  assert (HP0 : P (Some a0)) by (exists a0; reflexivity).
  assert (HPstep : forall w, P w -> exists v, kseq M w v /\ P v).
  { intros w [a ->]. destruct (Hstep a) as [b Hab]. exists (Some b).
    split; [exact Hab|exists b; reflexivity]. }
  destruct (LP M P (Some a0) (@escape_frame_complete A R) HP0 HPstep)
    as [si [[H0 Hnext] HP]].
  exists (fun i => match si i with Some a => a | None => a0 end).
  split; [now rewrite H0|]. intro i.
  specialize (Hnext i). destruct (HP i) as [a Ha], (HP (S i)) as [b Hb].
  rewrite Ha, Hb in Hnext |- *. exact Hnext.
Qed.

Theorem subset_path_lifting_iff_dependent_choice :
  subset_path_lifting <-> (forall A : Type, FunctionalDependentChoice_on A).
Proof.
  split; [exact subset_paths_give_dependent_choice|exact dependent_choice_gives_subset_paths].
Qed.

(** Guarded/natural recursion works when witnesses are provided as data.
    Turning a Prop-valued existential into this selector is the extra step;
    it is not performed by corecursion itself. *)
Lemma constructive_steps_give_paths : forall (A : Type) (R : A -> A -> Prop),
  (forall x, {y : A | R x y}) -> forall x0,
  exists f : nat -> A, f 0 = x0 /\ forall n, R (f n) (f (S n)).
Proof.
  intros A R next x0. exists (iterate_world (fun x => proj1_sig (next x)) x0).
  split; [reflexivity|]. intro n. exact (proj2_sig (next _)).
Qed.

(** The following conclusions have an explicit path-construction premise.
    They are NOT unconditional AU closure theorems. The generic premise is
    equivalent to functional dependent choice by the theorem above. *)
Theorem au_bad_path_assuming_paths : subset_path_lifting ->
  forall rt H phi psi M x w,
  gproper rt -> beta_coverage rt -> history_levels_ok H ->
  t_H rt = (t_G rt,S (List.length H)) :: H -> kripke_complete M ->
  au_bad rt H phi psi M x w ->
  exists si, path_reachable si w /\ forall i, ~ force M (si i) psi.
Proof.
  intros LP rt H phi psi M x w Hp HC HL Hroot HM Hb.
  assert (Hstep : forall v, au_live rt H phi psi M v ->
    exists u, kseq M v u /\ au_live rt H phi psi M u).
  { intros v [y Hy].
    destruct (@au_bad_step rt H phi psi M y v Hp HC HL Hroot HM Hy)
      as [Hno [z [u [Hvu [Hbad Hstate]]]]].
    exists u. split; [exact Hvu|exact (au_bad_live Hbad)]. }
  destruct (LP M (au_live rt H phi psi M) w HM (au_bad_live Hb) Hstep)
    as [si [Hpath Hall]].
  exists si. split; [exact Hpath|]. intro i.
  exact (@au_live_not_now rt H phi psi M (si i) Hp HC HM (Hall i)).
Qed.

Theorem au_bad_contradiction_assuming_paths : subset_path_lifting ->
  forall rt H phi psi M x w,
  gproper rt -> beta_coverage rt -> history_levels_ok H ->
  t_H rt = (t_G rt,S (List.length H)) :: H -> kripke_complete M ->
  au_bad rt H phi psi M x w -> False.
Proof.
  intros LP rt H phi psi M x w Hp HC HL Hroot HM Hb.
  destruct (@au_bad_path_assuming_paths LP rt H phi psi M x w Hp HC HL Hroot HM Hb)
    as [si [Hpath Hno]].
  destruct Hb as [Hr [Htheta HG]].
  destruct (HG _ Htheta si Hpath) as [k [Hpsi Hphi]]. exact (Hno k Hpsi).
Qed.

Theorem au_marked_child_unsatisfiable_assuming_paths : subset_path_lifting ->
  forall c H phi psi n,
  gproper c -> beta_coverage c -> history_levels_ok H ->
  t_H c = (t_G c,S (List.length H)) :: H ->
  In (aunt phi psi) (t_G c) -> In (aunt phi psi,n) (t_uev c) ->
  List.length H < n -> unsatable (t_G c).
Proof.
  intros LP c H phi psi n Hp HC HL Hroot Htheta HU Hn M w HM HG.
  apply (@au_bad_contradiction_assuming_paths LP c H phi psi M c w Hp HC HL Hroot HM).
  split.
  - constructor. exists n. split; [|lia].
    apply uev_lookup_complete; [exact (proper_uev_keys (proj1 Hp))|exact HU].
  - now split.
Qed.

Theorem covered_au_core_uev_bound_assuming_paths : subset_path_lifting ->
  forall c H phi psi n,
  gproper c -> beta_coverage c -> history_levels_ok H ->
  t_H c = (t_G c,S (List.length H)) :: H -> satable (t_G c) ->
  In (aunt phi psi) (t_G c) -> In (aunt phi psi,n) (t_uev c) ->
  n <= List.length H.
Proof.
  intros LP c H phi psi n Hp HC HL Hroot [M [w [HM HG]]] Htheta HU.
  destruct (le_dec n (List.length H)); [assumption|]. exfalso.
  exact (@au_marked_child_unsatisfiable_assuming_paths LP c H phi psi n Hp HC HL Hroot
    Htheta HU (ltac:(lia)) M w HM HG).
Qed.

Theorem au_marked_parent_unsatisfiable_assuming_paths : subset_path_lifting ->
  forall s c phi psi n,
  well_formed_seqt s -> In (t_dose c) (jump_child s) ->
  gproper c -> beta_coverage c -> In (aunt phi psi) (t_G c) ->
  In (aunt phi psi,n) (t_uev c) -> List.length (s_H s) < n -> unsatable (s_G s).
Proof.
  intros LP s c phi psi n Hwf Hchild Hp HC Htheta HU Hn.
  apply (@closed_real_child_closes_parent s (t_dose c) Hchild).
  exact (@au_marked_child_unsatisfiable_assuming_paths LP c (s_H s) phi psi n Hp HC
    (wf_history_levels Hwf)
    (@temporary_jump_child_history_shape s (t_dose c)
      (@jump_child_In_temporary s (t_dose c) Hchild)) Htheta HU Hn).
Qed.

(** Theorem 2.14's three Jump cases combined, still explicitly conditional
    on the missing general path principle. No properness of the marked
    parent is assumed. Closed real children are already handled separately
    by closed_real_child_closes_parent in the executable rule. *)
Theorem covered_marked_closes_assuming_paths : subset_path_lifting ->
  forall s xi (r : covered_marked_jump s xi),
  well_formed_seqt s -> unsatable (s_G s).
Proof.
  intros LP s xi r Hwf M w HM HG.
  destruct (@covered_marked_satisfying_core s xi r M w Hwf HM HG)
    as [c [v [theta [n [Hc [Hstep [HGc [Htheta [HU [Hn [Hhistory Hwfchild]]]]]]]]]]].
  pose proof (marked_children_proper (proj1_sig r)) as Hp.
  pose proof (proj2_sig r) as HC. rewrite Forall_forall in Hp, HC.
  destruct (@proper_uev_eventuality c theta n (Hp c Hc) HU) as [HE|HA].
  - destruct theta; try discriminate.
    pose proof (@covered_eu_core_uev_bound c (s_H s) theta1 theta2 n (Hp c Hc) (HC c Hc)
      (wf_history_levels Hwf) Hhistory (ex_intro _ M (ex_intro _ v (conj HM HGc))) Htheta HU). lia.
  - destruct theta; try discriminate.
    exact (@au_marked_child_unsatisfiable_assuming_paths LP c (s_H s) theta1 theta2 n
      (Hp c Hc) (HC c Hc) (wf_history_levels Hwf) Hhistory Htheta HU Hn M v HM HGc).
Qed.

(** A conditional interface, deliberately separate from covered_state_jump_rule.
    The project does not provide a value of subset_path_lifting, so this is
    not an available unconditional total Jump solver. *)
Definition covered_state_jump_rule_with_paths (LP : subset_path_lifting) s
  (Hwf : well_formed_seqt s) (Hsc : state_conditions s)
  (results : covered_child_results (jump_child s)) : covered_status s :=
  match @covered_state_jump_rule s Hwf Hsc results with
  | inl result => result
  | inr pending => covered_closed
      (@covered_marked_closes_assuming_paths LP s df_nnf (proj1_sig pending) Hwf)
  end.

(** A second way to avoid choice, independent of finite-world enumeration:
    in a deterministic complete frame, its already provided infinite path
    must follow every existentially proved bad successor. The general CTL
    frame is branching, so this result is intentionally model-specific. *)
Definition deterministic_frame (M : kripke) : Prop :=
  forall w u v, kseq M w u -> kseq M w v -> u = v.

Lemma deterministic_frame_subset_path : forall M,
  deterministic_frame M -> kripke_complete M ->
  forall (P : world M -> Prop) w,
  P w -> (forall v, P v -> exists u, kseq M v u /\ P u) ->
  exists si, path_reachable si w /\ forall i, P (si i).
Proof.
  intros M Hdet HM P w Hw Hstep.
  destruct (HM w) as [si [H0 Hnext]]. exists si. split; [now split|].
  intro i. induction i as [|i IH]; [now rewrite H0|].
  destruct (Hstep _ IH) as [u [Hiu Hu]].
  rewrite <- (Hdet _ _ _ Hiu (Hnext i)). exact Hu.
Qed.

Theorem au_bad_path_deterministic : forall rt H phi psi M x w,
  gproper rt -> beta_coverage rt -> history_levels_ok H ->
  t_H rt = (t_G rt,S (List.length H)) :: H ->
  kripke_complete M -> deterministic_frame M -> au_bad rt H phi psi M x w ->
  exists si, path_reachable si w /\ forall i, ~ force M (si i) psi.
Proof.
  intros rt H phi psi M x w Hp HC HL Hroot HM Hdet Hb.
  destruct (@deterministic_frame_subset_path M Hdet HM (au_live rt H phi psi M) w
    (au_bad_live Hb)
    (fun v Hv => @au_live_successor rt H phi psi M v Hp HC HL Hroot HM Hv))
    as [si [Hpath Hall]].
  exists si. split; [exact Hpath|]. intro i.
  exact (@au_live_not_now rt H phi psi M (si i) Hp HC HM (Hall i)).
Qed.

Theorem covered_au_core_uev_bound_deterministic : forall c H phi psi n M w,
  gproper c -> beta_coverage c -> history_levels_ok H ->
  t_H c = (t_G c,S (List.length H)) :: H ->
  kripke_complete M -> deterministic_frame M -> sat M w (t_G c) ->
  In (aunt phi psi) (t_G c) -> In (aunt phi psi,n) (t_uev c) ->
  n <= List.length H.
Proof.
  intros c H phi psi n M w Hp HC HL Hroot HM Hdet HG Htheta HU.
  destruct (le_dec n (List.length H)); [assumption|]. exfalso.
  assert (Hb : au_bad c H phi psi M c w).
  { split.
    - constructor. exists n. split; [|lia].
      apply uev_lookup_complete; [exact (proper_uev_keys (proj1 Hp))|exact HU].
    - now split. }
  destruct (@au_bad_path_deterministic c H phi psi M c w Hp HC HL Hroot HM Hdet Hb)
    as [si [Hpath Hno]].
  destruct (HG _ Htheta si Hpath) as [k [Hpsi Hphi]]. exact (Hno k Hpsi).
Qed.

(** A fixed covered AU loop used to test whether the choice issue is merely
    an artefact of the generic lifting lemma. The loop insists on not-p,
    AF p, and globally (p or EX not-p). Every discarded beta branch is
    contradictory, so this is not one of the earlier incomplete-coverage
    counterexamples. *)
Definition choice_atom := var EmptyString.
Definition choice_not_atom := neg EmptyString.
Definition choice_until := aunt choice_not_atom choice_atom.
Definition choice_guard := abef nnf_false (and choice_not_atom (anext choice_atom)).
Definition choice_disjunction := or choice_atom (enext choice_not_atom).
Definition choice_guard_next := or nnf_false (anext choice_guard).
Definition choice_gamma := [choice_not_atom;choice_guard;choice_until].
Definition choice_core : doseqt :=
  {| s_G := choice_gamma; s_H := [(choice_gamma,1)]; s_R := choice_gamma |}.
Definition choice_delay := beta2_child choice_until choice_core.
Definition choice_conjunction := and choice_not_atom (anext choice_until).
Definition choice_expanded := alpha_child choice_conjunction choice_delay.
Definition choice_guard_expanded := alpha_child choice_guard choice_expanded.
Definition choice_guard_delayed := beta2_child choice_guard_next choice_guard_expanded.
Definition choice_state := beta2_child choice_disjunction choice_guard_delayed.

Lemma choice_core_wf : well_formed_seqt choice_core.
Proof.
  constructor; [constructor|simpl; auto].
  - constructor; [intro H; inversion H|constructor].
  - apply incl_cl_list_self.
  - intros h [<-|H]; [apply incl_cl_list_self|contradiction].
Qed.

Lemma choice_delay_wf : well_formed_seqt choice_delay.
Proof. apply beta2_child_well_formed; [exact I|right; right; now left|exact choice_core_wf]. Qed.
Lemma choice_expanded_wf : well_formed_seqt choice_expanded.
Proof. apply alpha_child_well_formed; [exact I|now left|exact choice_delay_wf]. Qed.
Lemma choice_guard_expanded_wf : well_formed_seqt choice_guard_expanded.
Proof. apply alpha_child_well_formed; [exact I|right; right; right; now left|exact choice_expanded_wf]. Qed.
Lemma choice_guard_delayed_wf : well_formed_seqt choice_guard_delayed.
Proof. apply beta2_child_well_formed; [exact I|right; now left|exact choice_guard_expanded_wf]. Qed.
Lemma choice_state_wf : well_formed_seqt choice_state.
Proof. apply beta2_child_well_formed; [exact I|right; now left|exact choice_guard_delayed_wf]. Qed.

Lemma choice_state_gamma : s_G choice_state =
  [enext choice_not_atom;anext choice_guard;choice_not_atom;anext choice_until;choice_not_atom].
Proof. reflexivity. Qed.

Lemma choice_state_sc : state_conditions choice_state.
Proof.
  constructor; intros p Hp; rewrite choice_state_gamma in Hp.
  - destruct Hp as [H|[H|[H|[H|[H|[]]]]]]; discriminate.
  - destruct Hp as [<-|[<-|[<-|[<-|[<-|[]]]]]]; simpl; tauto.
  - destruct Hp as [<-|[<-|[<-|[<-|[<-|[]]]]]]; simpl; tauto.
Qed.

Lemma choice_state_children : jump_child choice_state = [].
Proof.
  unfold jump_child. change (filter (fun c => negb (jump_child_blocked choice_state c))
    [{|s_G := choice_gamma; s_H := (choice_gamma,2)::s_H choice_state; s_R := s_R choice_state|}] = []).
  unfold jump_child_blocked. cbn [filter s_G].
  destruct (get_blocker_G choice_gamma choice_state) as [Hb|Hno]; [reflexivity|].
  exfalso. apply Hno. constructor. apply eqset_refl.
Qed.

Definition choice_leaf_info : covered_open_info choice_state :=
  @covered_state_jump_open choice_state [] choice_state_wf choice_state_sc
    (eq_sym choice_state_children) (Forall_nil _) (fun c H => False_rect _ H)
    (Forall_nil _) eq_refl.

Lemma choice_until_first_closed : unsatable (s_G (beta1_child choice_until choice_core)).
Proof.
  apply (@unsat_contra EmptyString _). split; [now left|right; now left].
Qed.
Lemma choice_guard_first_closed : unsatable (s_G (beta1_child choice_guard_next choice_guard_expanded)).
Proof.
  intros M w HM HG. apply (@nnf_false_is_false M w). apply HG. now left.
Qed.
Lemma choice_disjunction_first_closed : unsatable (s_G (beta1_child choice_disjunction choice_guard_delayed)).
Proof.
  apply (@unsat_contra EmptyString _). split; [now left|right; right; now left].
Qed.

Definition choice_guard_delayed_info : covered_open_info choice_guard_delayed :=
  @covered_beta_single_open false choice_guard_delayed choice_guard_delayed_wf choice_disjunction
    I (or_intror (or_introl eq_refl)) choice_leaf_info choice_disjunction_first_closed.
Definition choice_guard_expanded_info : covered_open_info choice_guard_expanded :=
  @covered_beta_single_open false choice_guard_expanded choice_guard_expanded_wf choice_guard_next
    I (or_intror (or_introl eq_refl)) choice_guard_delayed_info choice_guard_first_closed.
Definition choice_expanded_info : covered_open_info choice_expanded :=
  @covered_alpha_open choice_expanded choice_expanded_wf choice_guard
    I (or_intror (or_intror (or_intror (or_introl eq_refl)))) choice_guard_expanded_info.
Definition choice_delay_info : covered_open_info choice_delay :=
  @covered_alpha_open choice_delay choice_delay_wf choice_conjunction I (or_introl eq_refl) choice_expanded_info.
Definition choice_core_info : covered_open_info choice_core :=
  @covered_beta_single_open false choice_core choice_core_wf choice_until
    I (or_intror (or_intror (or_introl eq_refl))) choice_delay_info choice_until_first_closed.
Definition choice_core_tree := projT1 (proj1_sig choice_core_info).

Lemma choice_leaf_uev : t_uev (projT1 (proj1_sig choice_leaf_info)) = [(choice_until,1)].
Proof.
  change (jump_uev choice_state [] = [(choice_until,1)]).
  unfold jump_uev, jump_raw_uev.
  assert (HB : get_blocked_jump choice_state (temporary_jump_child choice_state)
    = repeat (choice_gamma,1) 1).
  { apply singleton_history_blocked_values; [reflexivity|].
    change (Forall (fun c => s_G c = choice_gamma)
      [{|s_G := choice_gamma;s_H := (choice_gamma,2)::s_H choice_state;s_R := s_R choice_state|}]).
    repeat constructor. }
  rewrite HB. reflexivity.
Qed.

Lemma choice_core_tree_uev : t_uev choice_core_tree = [(choice_until,1)].
Proof.
  unfold choice_core_tree, choice_core_info. rewrite covered_beta_single_open_node.
  change (t_uev (projT1 (proj1_sig choice_delay_info)) = [(choice_until,1)]).
  unfold choice_delay_info. rewrite covered_alpha_open_node.
  change (t_uev (projT1 (proj1_sig choice_expanded_info)) = [(choice_until,1)]).
  unfold choice_expanded_info. rewrite covered_alpha_open_node.
  change (t_uev (projT1 (proj1_sig choice_guard_expanded_info)) = [(choice_until,1)]).
  unfold choice_guard_expanded_info. rewrite covered_beta_single_open_node.
  change (t_uev (projT1 (proj1_sig choice_guard_delayed_info)) = [(choice_until,1)]).
  unfold choice_guard_delayed_info. rewrite covered_beta_single_open_node.
  exact choice_leaf_uev.
Qed.

Lemma choice_core_tree_certificate :
  gproper choice_core_tree /\ beta_coverage choice_core_tree /\
  t_dose choice_core_tree = choice_core.
Proof.
  pose proof (proj2_sig (projT2 (proj1_sig choice_core_info))) as [Hp Hd].
  split; [exact Hp|]. split; [exact (proj2_sig choice_core_info)|exact Hd].
Qed.

Definition choice_core_tree_filler : local_filler choice_core_tree :=
  proj1_sig (projT2 (proj1_sig choice_core_info)).

Definition choice_frame (A : Type) (R : A -> A -> Prop) : kripke :=
  {| world := option A;
     kseq := kseq (escape_frame R);
     val := fun w _ => match w with None => True | Some _ => False end |}.

Lemma choice_frame_complete : forall A R, kripke_complete (@choice_frame A R).
Proof. intros A R. exact (@escape_frame_complete A R). Qed.

Lemma choice_frame_guard : forall A (R : A -> A -> Prop),
  (forall a, exists b, R a b) -> forall w, force (choice_frame R) w choice_guard.
Proof.
  intros A R HR w si Hpath k [Hnot Hnext].
  destruct (si k) as [a|] eqn:E.
  - destruct (HR a) as [b Hab]. exfalso. exact (Hnext (Some b) Hab).
  - exfalso. exact (Hnot I).
Qed.

Lemma choice_path_never_sink : forall A (R : A -> A -> Prop) a0 si,
  path_reachable (M := choice_frame R) si (Some a0) ->
  (forall i, si i <> None) ->
  exists f : nat -> A, f 0 = a0 /\ forall i, R (f i) (f (S i)).
Proof.
  intros A R a0 si [H0 Hnext] Hno.
  exists (fun i => match si i with Some a => a | None => a0 end).
  split; [now rewrite H0|]. intro i. specialize (Hnext i).
  destruct (si i) as [a|] eqn:Ea; [|exfalso; exact (Hno i Ea)].
  destruct (si (S i)) as [b|] eqn:Eb; [exact Hnext|exfalso; exact (Hno (S i) Eb)].
Qed.

Lemma choice_frame_until_if_no_chain : forall A (R : A -> A -> Prop) a0,
  ~ (exists f : nat -> A, f 0 = a0 /\ forall i, R (f i) (f (S i))) ->
  force (choice_frame R) (Some a0) choice_until.
Proof.
  intros A R a0 Hno si Hpath.
  assert (Hsome : exists k, si k = None).
  { apply Classical_Prop.NNPP. intro Hnever. apply Hno.
    apply (@choice_path_never_sink A R a0 si Hpath).
    intros i Hi. apply Hnever. now exists i. }
  destruct (least_nat_witness (fun k => si k = None) Hsome) as [k [Hk Hleast]].
  exists k. split.
  - rewrite Hk. exact I.
  - intros i Hi. destruct (si i) as [a|] eqn:E.
    + simpl. tauto.
    + exfalso. specialize (Hleast i E). lia.
Qed.

Lemma choice_gamma_if_no_chain : forall A (R : A -> A -> Prop) a0,
  (forall a, exists b, R a b) ->
  ~ (exists f : nat -> A, f 0 = a0 /\ forall i, R (f i) (f (S i))) ->
  sat (choice_frame R) (Some a0) choice_gamma.
Proof.
  intros A R a0 HR Hno eta [<-|[<-|[<-|H]]].
  - simpl. tauto.
  - exact (@choice_frame_guard A R HR (Some a0)).
  - exact (@choice_frame_until_if_no_chain A R a0 Hno).
  - contradiction.
Qed.

Theorem choice_gamma_unsatisfiable_requires_dependent_choice :
  unsatable choice_gamma -> forall A : Type, FunctionalDependentChoice_on A.
Proof.
  intros Hu A R HR a0. apply Classical_Prop.NNPP. intro Hno.
  exact (Hu (choice_frame R) (Some a0) (@choice_frame_complete A R)
    (@choice_gamma_if_no_chain A R a0 HR Hno)).
Qed.

(** Exact semantic-bound interface with all the structural premises proposed
    for a legitimate recursive core. This is only a named proposition. *)
Definition au_core_semantic_bound : Prop :=
  forall c H phi psi n,
    gproper c -> beta_coverage c -> local_filler c ->
    well_formed_seqt (t_dose c) ->
    t_H c = (t_G c,S (List.length H)) :: H ->
    satable (t_G c) -> In (aunt phi psi) (t_G c) ->
    In (aunt phi psi,n) (t_uev c) -> n <= List.length H.

Theorem au_core_bound_requires_dependent_choice :
  au_core_semantic_bound -> forall A : Type, FunctionalDependentChoice_on A.
Proof.
  intro Bound. apply choice_gamma_unsatisfiable_requires_dependent_choice.
  intros M w HM HG.
  destruct choice_core_tree_certificate as [Hp [HC Hd]].
  pose proof choice_core_tree_filler as HF.
  assert (Hgamma : t_G choice_core_tree = choice_gamma) by (unfold t_G; now rewrite Hd).
  assert (Hwf : well_formed_seqt (t_dose choice_core_tree)) by (rewrite Hd; exact choice_core_wf).
  assert (Hhistory : t_H choice_core_tree = (t_G choice_core_tree,1)::[]).
  { unfold t_H. rewrite Hd, Hgamma. reflexivity. }
  assert (Hsat : satable (t_G choice_core_tree)).
  { rewrite Hgamma. exists M,w. now split. }
  assert (Htheta : In choice_until (t_G choice_core_tree)) by (rewrite Hgamma; right; right; now left).
  assert (HU : In (choice_until,1) (t_uev choice_core_tree)) by (rewrite choice_core_tree_uev; now left).
  pose proof (Bound choice_core_tree [] choice_not_atom choice_atom 1 Hp HC HF Hwf Hhistory Hsat Htheta HU).
  simpl in H. lia.
Qed.

Theorem dependent_choice_gives_au_core_bound :
  (forall A : Type, FunctionalDependentChoice_on A) -> au_core_semantic_bound.
Proof.
  intros DC c H phi psi n Hp HC HF Hwf Hhistory Hsat Htheta HU.
  apply (@covered_au_core_uev_bound_assuming_paths (dependent_choice_gives_subset_paths DC)
    c H phi psi n Hp HC); try assumption.
  pose proof (wf_history_levels Hwf) as HL. change (history_levels_ok (t_H c)) in HL.
  rewrite Hhistory in HL. exact (proj2 HL).
Qed.

Theorem au_core_semantic_bound_iff_dependent_choice :
  au_core_semantic_bound <-> (forall A : Type, FunctionalDependentChoice_on A).
Proof.
  split; [exact au_core_bound_requires_dependent_choice|exact dependent_choice_gives_au_core_bound].
Qed.

(** The same core is a genuine real child of a well-formed temporal parent.
    This rules out inherited-history or missing-parent explanations of the
    dependency on choice. *)
Definition choice_parent : doseqt :=
  {| s_G := [enext choice_not_atom;anext choice_guard;anext choice_until];
     s_H := []; s_R := choice_gamma |}.

Lemma choice_parent_wf : well_formed_seqt choice_parent.
Proof.
  constructor; [constructor|exact I].
  - constructor.
  - assert (HG : In choice_guard (cl_list choice_gamma)) by
      (apply incl_cl_list_self; right; now left).
    assert (HU : In choice_until (cl_list choice_gamma)) by
      (apply incl_cl_list_self; right; right; now left).
    destruct (@in_cl_list_alpha choice_guard choice_gamma I HG) as [HD HN].
    destruct (@in_cl_list_beta choice_disjunction choice_gamma I HD) as [_ HEX].
    destruct (@in_cl_list_beta choice_guard_next choice_gamma I HN) as [_ HAXG].
    destruct (@in_cl_list_beta choice_until choice_gamma I HU) as [_ Hconj].
    destruct (@in_cl_list_alpha choice_conjunction choice_gamma I Hconj) as [_ HAXU].
    intros eta [<-|[<-|[<-|H]]]; [exact HEX|exact HAXG|exact HAXU|contradiction].
  - intros h Hh. contradiction.
Qed.

Lemma choice_parent_sc : state_conditions choice_parent.
Proof.
  constructor; intros eta [H|[H|[H|[]]]];
    try discriminate; subst eta; simpl; tauto.
Qed.

Lemma choice_parent_children : jump_child choice_parent = [choice_core].
Proof. reflexivity. Qed.

Lemma choice_parent_markb : jump_markb choice_parent [choice_core_tree] = true.
Proof.
  apply (proj2 (@jump_markb_spec choice_parent [choice_core_tree] df_upseqt df_nnf)).
  right. exists choice_core_tree,choice_until,1. split; [now left|].
  destruct choice_core_tree_certificate as [Hp [HC Hd]].
  split; [unfold t_G; rewrite Hd; right; right; now left|].
  split; [rewrite choice_core_tree_uev; now left|simpl; lia].
Qed.

Definition choice_parent_marked : covered_marked_jump choice_parent (enext choice_not_atom).
Proof.
  refine (exist _ {| marked_children := [choice_core_tree];
    marked_computed := choice_parent_markb |} _).
  constructor; [exact (proj1 (proj2 choice_core_tree_certificate))|constructor].
  Unshelve.
  - rewrite choice_parent_children. simpl. rewrite (proj2 (proj2 choice_core_tree_certificate)). reflexivity.
  - constructor; [exact (proj1 choice_core_tree_certificate)|constructor].
  - intros c Hc. assert (E : c = choice_core_tree) by
      (destruct Hc as [E|Hc]; [symmetry; exact E|contradiction]).
    subst c. exact choice_core_tree_filler.
Defined.

Lemma choice_gamma_satisfies_parent : forall M w,
  kripke_complete M -> sat M w choice_gamma -> sat M w (s_G choice_parent).
Proof.
  intros M w HM HG.
  pose proof (@unsat_beta1_sat_beta2 M HM w choice_until choice_core I
    (or_intror (or_intror (or_introl eq_refl))) HG choice_until_first_closed) as H1.
  pose proof (@sat_alpha_child M HM w choice_conjunction choice_delay I
    (or_introl eq_refl) H1) as H2.
  pose proof (@sat_alpha_child M HM w choice_guard choice_expanded I
    (or_intror (or_intror (or_intror (or_introl eq_refl)))) H2) as H3.
  pose proof (@unsat_beta1_sat_beta2 M HM w choice_guard_next choice_guard_expanded I
    (or_intror (or_introl eq_refl)) H3 choice_guard_first_closed) as H4.
  pose proof (@unsat_beta1_sat_beta2 M HM w choice_disjunction choice_guard_delayed I
    (or_intror (or_introl eq_refl)) H4 choice_disjunction_first_closed) as H5.
  change (sat M w (s_G choice_state)) in H5. rewrite choice_state_gamma in H5.
  intros eta [<-|[<-|[<-|H]]].
  - apply H5. now left.
  - apply H5. right; now left.
  - apply H5. right; right; right; now left.
  - contradiction.
Qed.

Definition covered_marked_closure : Prop :=
  forall s xi, well_formed_seqt s -> state_conditions s ->
    nnf_isjump xi -> In xi (s_G s) -> covered_marked_jump s xi -> unsatable (s_G s).

Theorem covered_marked_closure_requires_dependent_choice :
  covered_marked_closure -> forall A : Type, FunctionalDependentChoice_on A.
Proof.
  intro Close. apply choice_gamma_unsatisfiable_requires_dependent_choice.
  intros M w HM HG.
  exact (Close choice_parent (enext choice_not_atom) choice_parent_wf choice_parent_sc
    I (or_introl eq_refl) choice_parent_marked M w HM (choice_gamma_satisfies_parent HM HG)).
Qed.

Theorem dependent_choice_gives_covered_marked_closure :
  (forall A : Type, FunctionalDependentChoice_on A) -> covered_marked_closure.
Proof.
  intros DC s xi Hwf Hsc Hxi Hin r.
  exact (@covered_marked_closes_assuming_paths (dependent_choice_gives_subset_paths DC) s xi r Hwf).
Qed.

Theorem covered_marked_closure_iff_dependent_choice :
  covered_marked_closure <-> (forall A : Type, FunctionalDependentChoice_on A).
Proof.
  split; [exact covered_marked_closure_requires_dependent_choice|exact dependent_choice_gives_covered_marked_closure].
Qed.

Theorem covered_loop_state_rule_returns_open : exists i,
  @covered_state_jump_rule covered_loop_parent covered_loop_parent_wf covered_loop_parent_sc
    covered_loop_results = inl (covered_open i).
Proof.
  pose proof covered_loop_info_node as Hnode.
  unfold covered_state_jump_rule, covered_loop_results.
  remember covered_loop_core_info as ci eqn:E in *.
  destruct ci as [[c [F [Hp Hd]]] Hcov]. cbn in Hnode. subst c.
  cbn [covered_aggregate_children covered_collected_nodes].
  destruct (Bool.bool_dec (jump_markb covered_loop_parent [covered_loop_tree]) true) as [Hm|Hm].
  - exfalso. pose proof covered_loop_unmarked. congruence.
  - eexists. reflexivity.
Qed.

Theorem covered_loop_rule_with_paths_returns_open : forall LP, exists i,
  @covered_state_jump_rule_with_paths LP covered_loop_parent covered_loop_parent_wf covered_loop_parent_sc
    covered_loop_results = covered_open i.
Proof.
  intro LP. destruct covered_loop_state_rule_returns_open as [i Hi]. exists i.
  unfold covered_state_jump_rule_with_paths. now rewrite Hi.
Qed.

Definition choice_parent_results : covered_child_results (jump_child choice_parent) :=
  covered_results_cons (covered_open choice_core_info) covered_results_nil.

Lemma choice_parent_has_no_eu_mark : jump_eu_markb choice_parent [choice_core_tree] = false.
Proof.
  unfold jump_eu_markb, child_large_eu_uevb. cbn [existsb].
  rewrite choice_core_tree_uev. reflexivity.
Qed.

Theorem choice_parent_rule_returns_pending : exists pending,
  @covered_state_jump_rule choice_parent choice_parent_wf choice_parent_sc choice_parent_results = inr pending.
Proof.
  assert (Hnode : projT1 (proj1_sig choice_core_info) = choice_core_tree) by reflexivity.
  unfold covered_state_jump_rule, choice_parent_results.
  remember choice_core_info as ci eqn:E in *.
  destruct ci as [[c [F [Hp Hd]]] Hcov]. cbn in Hnode. subst c.
  cbn [covered_aggregate_children covered_collected_nodes].
  destruct (Bool.bool_dec (jump_markb choice_parent [choice_core_tree]) true) as [Hm|Hm].
  - destruct (Bool.bool_dec (jump_eu_markb choice_parent [choice_core_tree]) true) as [HE|HE].
    + exfalso. pose proof choice_parent_has_no_eu_mark. congruence.
    + eexists. reflexivity.
  - exfalso. exact (Hm choice_parent_markb).
Qed.

(** Data-valued bad successors. This interface implements iteration directly
    when the successor witnesses are supplied as sigma data from the start.
    It does not convert the Prop-valued [au_bad_step] into a selector. *)
Definition au_bad_configuration rt H phi psi M : Type :=
  {x : ptree & {w : world M | au_bad rt H phi psi M x w}}.

Definition au_bad_world rt H phi psi M
  (b : au_bad_configuration rt H phi psi M) : world M :=
  proj1_sig (projT2 b).

Definition au_bad_next_data rt H phi psi M : Type :=
  forall b : au_bad_configuration rt H phi psi M,
    {b' : au_bad_configuration rt H phi psi M |
      kseq M (au_bad_world b) (au_bad_world b')}.

Lemma au_bad_next_pointwise : forall rt H phi psi M,
  gproper rt -> beta_coverage rt -> history_levels_ok H ->
  t_H rt = (t_G rt,S (List.length H)) :: H -> kripke_complete M ->
  forall b : au_bad_configuration rt H phi psi M,
    exists b' : au_bad_configuration rt H phi psi M,
      kseq M (au_bad_world b) (au_bad_world b').
Proof.
  intros rt H phi psi M Hp HC HL Hroot HM [x [w Hb]].
  destruct (@au_bad_step rt H phi psi M x w Hp HC HL Hroot HM Hb)
    as [_ [y [v [Hstep [Hy Hrest]]]]].
  exists (existT _ y (exist _ v Hy)). exact Hstep.
Qed.

Definition au_bad_path_from_sigma_step rt H phi psi M
  (next : au_bad_next_data rt H phi psi M)
  (b : au_bad_configuration rt H phi psi M) :
  {si : path M | path_reachable si (au_bad_world b) /\
    forall i, au_live rt H phi psi M (si i)}.
Proof.
  set (step := fun c => proj1_sig (next c)).
  set (run := iterate_world step b).
  exists (fun i => au_bad_world (run i)). split.
  - split; [reflexivity|]. intro i. exact (proj2_sig (next (run i))).
  - intro i. destruct (run i) as [x [w Hb]].
    exact (au_bad_live Hb).
Defined.

Theorem au_bad_sigma_contradiction : forall rt H phi psi M,
  gproper rt -> beta_coverage rt -> kripke_complete M ->
  au_bad_next_data rt H phi psi M ->
  au_bad_configuration rt H phi psi M -> False.
Proof.
  intros rt H phi psi M Hp HC HM next b.
  destruct (@au_bad_path_from_sigma_step rt H phi psi M next b)
    as [si [Hpath Hlive]].
  destruct b as [x [w [Hr [Htheta HG]]]].
  destruct (HG _ Htheta si Hpath) as [k [Hpsi Hprefix]].
  exact (@au_live_not_now rt H phi psi M (si k) Hp HC HM (Hlive k) Hpsi).
Qed.

(** Audit of the first semantic witness. Merely changing the EX witness to
    sigma data, while retaining the existing [force] as input, already asks
    for constructive indefinite description. These are interface types and
    proved conversions, not installed choice axioms. *)
Definition ex_successor_data : Type :=
  forall (M : kripke) (w : world M) theta,
    kripke_complete M -> force M w (enext theta) ->
    {v : world M | kseq M w v /\ force M v theta}.

Definition witness_frame (A : Type) (P : A -> Prop) : kripke :=
  {| world := option A;
     kseq := fun _ _ => True;
     val := fun w _ => match w with Some a => P a | None => False end |}.

Lemma witness_frame_complete : forall A P,
  kripke_complete (@witness_frame A P).
Proof.
  intros A P w. exists (fun _ => w). split; [reflexivity|]. intro i. exact I.
Qed.

Lemma witness_frame_ex : forall A (P : A -> Prop),
  (exists a, P a) -> force (witness_frame P) None (enext (var EmptyString)).
Proof.
  intros A P [a Ha]. exists (Some a). split; [exact I|exact Ha].
Qed.

Definition ex_successor_data_to_description (select : ex_successor_data) :
  forall A : Type, ConstructiveIndefiniteDescription_on A.
Proof.
  intros A P HP.
  destruct (select (witness_frame P) None (var EmptyString)
    (@witness_frame_complete A P) (@witness_frame_ex A P HP))
    as [[a|] [Hedge Ha]].
  - exists a. exact Ha.
  - contradiction.
Defined.

Definition description_to_ex_successor_data
  (describe : forall A : Type, ConstructiveIndefiniteDescription_on A) :
  ex_successor_data.
Proof.
  intros M w theta HM HE.
  exact (describe (world M) (fun v => kseq M w v /\ force M v theta) HE).
Defined.

Theorem ex_successor_data_iff_description :
  inhabited ex_successor_data <->
  inhabited (forall A : Type, ConstructiveIndefiniteDescription_on A).
Proof.
  split; intros [H]; constructor.
  - exact (ex_successor_data_to_description H).
  - exact (description_to_ex_successor_data H).
Qed.
