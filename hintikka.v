Require Import utils nnf closure semantics seqt ptree proper unravel.
From Stdlib Require Import List Arith Lia Relations Relation_Operators Classical Wellfounded.
Import ListNotations.
Set Implicit Arguments.

(** A Hintikka label describes one temporal state, including formulas
    discharged by its finite propositional expansion. *)
Record pre_hintikka (hl : list nnf) : Prop := {
  htk_no_contra : forall p, In (var p) hl -> ~ In (neg p) hl;
  htk_alpha : forall phi, nnf_isalpha phi -> In phi hl ->
    In (nnf_alpha1 phi) hl /\ In (nnf_alpha2 phi) hl;
  htk_beta : forall phi, nnf_isbeta phi -> In phi hl ->
    In (nnf_beta1 phi) hl \/ In (nnf_beta2 phi) hl
}.

Section ModelConstruction.
Variable Tl : ltree.
Hypothesis gpt : gproper (l_root Tl).

Definition config_proper (u : uconfig Tl) : proper (u_node u) :=
  l_desceq_proper gpt (u_in_root u).

(** Each block ends at its first temporal state. Propositional choices are
    those of psgu, so their alternation is retained across loop edges. *)
Inductive expansion : uconfig Tl -> list (uconfig Tl) -> uconfig Tl -> Prop :=
| expansion_state : forall u, t_isjump (u_node u) -> expansion u [u] u
| expansion_step : forall u v us s,
    ~ t_isjump (u_node u) -> psgu u v -> expansion v us s ->
    expansion u (u :: us) s.

Definition block_label (us : list (uconfig Tl)) : list nnf :=
  flat_map (fun u => t_G (u_node u)) us.

Lemma expansion_exists : forall n u, tree_size (u_node u) <= n ->
  {us : list (uconfig Tl) & {s : uconfig Tl | expansion u us s}}.
Proof.
  induction n as [|n IH]; intros u Hsize.
  - destruct (u_node u); simpl in Hsize; lia.
  - destruct (t_isstate_dec (u_node u)) as [Hj|Hj].
    + exists [u], u. now constructor.
    + destruct (choose_futr gpt u) as [v Hv].
      pose proof (child_lt_tree_size (sgu_nonjump Hv Hj)) as Hlt.
      destruct (IH v (ltac:(lia))) as [us [s Hs]].
      exists (u :: us), s. econstructor; eauto.
Defined.

Definition expansion_data (u : uconfig Tl) :=
  expansion_exists u (Nat.le_refl (tree_size (u_node u))).
Definition block (u : uconfig Tl) := projT1 (expansion_data u).
Definition endpoint (u : uconfig Tl) := proj1_sig (projT2 (expansion_data u)).
Definition label (u : uconfig Tl) := block_label (block u).

Lemma expansion_data_spec : forall u, expansion u (block u) (endpoint u).
Proof. intro u. exact (proj2_sig (projT2 (expansion_data u))). Qed.

Lemma expansion_endpoint : forall u us s, expansion u us s -> t_isjump (u_node s).
Proof. intros u us s H; induction H; assumption. Qed.

Lemma endpoint_isstate : forall u, t_isjump (u_node (endpoint u)).
Proof. intro u. eapply expansion_endpoint, expansion_data_spec. Qed.

Lemma expansion_origin : forall u us s, expansion u us s ->
  incl (t_G (u_node u)) (block_label us).
Proof.
  intros u us s H; destruct H; unfold block_label; simpl;
    intros phi Hphi; apply in_or_app; now left.
Qed.

Lemma origin_in_label : forall u, incl (t_G (u_node u)) (label u).
Proof. intro u. apply (expansion_origin (expansion_data_spec u)). Qed.

Lemma nonjump_deterministic : forall (u v w : uconfig Tl),
  ~ t_isjump (u_node u) -> psgu u v -> psgu u w -> v = w.
Proof.
  intros u v w Hnj Hv Hw. apply psgu_iff_next_nodes in Hv, Hw.
  destruct Hv as [Htv Hnv], Hw as [Htw Hnw].
  apply uconfig_ext; [congruence|].
  destruct u as [tr x Hx]; destruct x; simpl in *; try contradiction;
    destruct Hnv as [<-|[]]; destruct Hnw as [<-|[]]; reflexivity.
Qed.

Lemma expansion_unique : forall u us s, expansion u us s ->
  forall vs t, expansion u vs t -> us = vs /\ s = t.
Proof.
  intros u us s H; induction H; intros vs t Ht; inversion Ht as [u0 Hj | u0 v0 vs0 t0 Hnj0 Hstep0 Hexp0]; subst.
  - auto.
  - contradiction.
  - contradiction.
  - assert (v = v0) by (eapply nonjump_deterministic; eauto).
    subst v0. destruct (IHexpansion _ _ Hexp0); subst; auto.
Qed.

Lemma expansion_nonempty : forall u us s, expansion u us s -> us <> [].
Proof. intros u us s H; destruct H; discriminate. Qed.

Lemma expansion_last : forall u us s, expansion u us s -> In s us.
Proof. intros u us s H; induction H; simpl; auto. Qed.

Lemma endpoint_in_label : forall u,
  incl (t_G (u_node (endpoint u))) (label u).
Proof.
  intros u phi Hphi. unfold label, block_label. apply in_flat_map.
  exists (endpoint u). split; [apply (expansion_last (expansion_data_spec u))|assumption].
Qed.

Lemma nonjump_rule : forall (u v : uconfig Tl),
  ~ t_isjump (u_node u) -> psgu u v ->
  exists xi,
    (nnf_isalpha xi /\ t_dose (u_node v) = alpha_child xi (t_dose (u_node u))) \/
    (nnf_isbeta xi /\
      (t_dose (u_node v) = beta1_child xi (t_dose (u_node u)) \/
       t_dose (u_node v) = beta2_child xi (t_dose (u_node u)))).
Proof.
  intros u v Hnj Hstep.
  pose proof (sgu_nonjump Hstep Hnj) as Hch.
  pose proof (prinform_ok (config_proper u)) as Hp.
  pose proof (downward_ok (config_proper u)) as Hd.
  destruct (u_node u); simpl in Hnj, Hch, Hp, Hd; try contradiction;
    exists n; [left|right|right|right].
  - rewrite Hch. auto.
  - rewrite Hch. auto.
  - rewrite Hch. auto.
  - destruct Hd as [H1 H2]. destruct Hch as [-> | ->]; auto.
Qed.

Lemma nonjump_keeps_atomic_next : forall (u v : uconfig Tl) phi,
  ~ t_isjump (u_node u) -> psgu u v ->
  (nnf_isatomic phi \/ nnf_isjump phi) ->
  In phi (t_G (u_node u)) -> In phi (t_G (u_node v)).
Proof.
  intros u v phi Hnj Hstep Hkind Hin.
  destruct (nonjump_rule Hnj Hstep) as [xi [[Hxi Heq]|[Hxi [Heq|Heq]]]];
    assert (Hneq : phi <> xi) by (intro E; subst; destruct xi; simpl in *; tauto);
    unfold t_G; rewrite Heq; simpl;
    pose proof (in_in_remove nnf_eqdec _ Hneq Hin); tauto.
Qed.

Lemma nonjump_alpha : forall (u v : uconfig Tl) phi,
  ~ t_isjump (u_node u) -> psgu u v -> nnf_isalpha phi ->
  In phi (t_G (u_node u)) ->
  In phi (t_G (u_node v)) \/
  (In (nnf_alpha1 phi) (t_G (u_node v)) /\
   In (nnf_alpha2 phi) (t_G (u_node v))).
Proof.
  intros u v phi Hnj Hstep Ha Hin.
  destruct (nonjump_rule Hnj Hstep) as [xi [[Hxi Heq]|[Hxi [Heq|Heq]]]];
    destruct (nnf_eqdec phi xi) as [E|E];
    try (subst; destruct xi; simpl in *; contradiction);
    unfold t_G; rewrite Heq; simpl.
  all: try (subst; tauto).
  all: pose proof (in_in_remove nnf_eqdec _ E Hin); tauto.
Qed.

Lemma nonjump_beta : forall (u v : uconfig Tl) phi,
  ~ t_isjump (u_node u) -> psgu u v -> nnf_isbeta phi ->
  In phi (t_G (u_node u)) ->
  In phi (t_G (u_node v)) \/
  In (nnf_beta1 phi) (t_G (u_node v)) \/
  In (nnf_beta2 phi) (t_G (u_node v)).
Proof.
  intros u v phi Hnj Hstep Hb Hin.
  destruct (nonjump_rule Hnj Hstep) as [xi [[Hxi Heq]|[Hxi [Heq|Heq]]]];
    destruct (nnf_eqdec phi xi) as [E|E];
    try (subst; destruct xi; simpl in *; contradiction);
    unfold t_G; rewrite Heq; simpl.
  all: try (subst; tauto).
  all: pose proof (in_in_remove nnf_eqdec _ E Hin); tauto.
Qed.

Lemma expansion_atomic_next : forall u us s, expansion u us s -> forall phi,
  (nnf_isatomic phi \/ nnf_isjump phi) ->
  In phi (block_label us) -> In phi (t_G (u_node s)).
Proof.
  intros u us s H; induction H; intros phi Hkind Hin.
  - unfold block_label in Hin; simpl in Hin. rewrite app_nil_r in Hin. exact Hin.
  - change (In phi (t_G (u_node u) ++ block_label us)) in Hin.
    apply in_app_or in Hin. apply IHexpansion; [assumption|].
    destruct Hin as [Hin|Hin]; [|assumption].
    apply (expansion_origin H1). eapply nonjump_keeps_atomic_next; eauto.
Qed.

Lemma expansion_prehintikka : forall u us s, expansion u us s ->
  pre_hintikka (block_label us).
Proof.
  intros u us s H; induction H.
  - unfold block_label; simpl; rewrite app_nil_r.
    pose proof (state_has_sc (config_proper u) H) as Hsc.
    constructor.
    + exact (sc_no_contra Hsc).
    + intros phi Ha Hin. exfalso. exact (sc_no_alpha Hsc phi Hin Ha).
    + intros phi Hb Hin. exfalso. exact (sc_no_beta Hsc phi Hin Hb).
  - change (pre_hintikka (t_G (u_node u) ++ block_label us)).
    constructor.
    + intros p Hp Hn.
      assert (He : expansion u (u :: us) s) by (econstructor; eauto).
      apply (sc_no_contra (state_has_sc (config_proper s) (expansion_endpoint He)) p).
      * eapply expansion_atomic_next; [exact He|left; exact I|exact Hp].
      * eapply expansion_atomic_next; [exact He|left; exact I|exact Hn].
    + intros phi Ha Hin. apply in_app_or in Hin.
      assert (HH : In (nnf_alpha1 phi) (block_label us) /\ In (nnf_alpha2 phi) (block_label us)).
      { destruct Hin as [Hin|Hin].
        - destruct (nonjump_alpha phi H H0 Ha Hin) as [Hphi|[H1a H2a]].
          + apply (htk_alpha IHexpansion phi Ha), (expansion_origin H1); assumption.
          + split; apply (expansion_origin H1); assumption.
        - apply (htk_alpha IHexpansion phi Ha Hin). }
      destruct HH; split; apply in_or_app; now right.
    + intros phi Hb Hin. apply in_app_or in Hin.
      assert (HH : In (nnf_beta1 phi) (block_label us) \/ In (nnf_beta2 phi) (block_label us)).
      { destruct Hin as [Hin|Hin].
        - destruct (nonjump_beta phi H H0 Hb Hin) as [Hphi|[Hphi|Hphi]].
          + apply (htk_beta IHexpansion phi Hb), (expansion_origin H1); assumption.
          + left; apply (expansion_origin H1); assumption.
          + right; apply (expansion_origin H1); assumption.
        - apply (htk_beta IHexpansion phi Hb Hin). }
      destruct HH; [left|right]; apply in_or_app; now right.
Qed.

Lemma label_prehintikka : forall u, pre_hintikka (label u).
Proof. intro u. apply (expansion_prehintikka (expansion_data_spec u)). Qed.

Lemma label_next_endpoint : forall u phi, nnf_isjump phi ->
  In phi (label u) -> In phi (t_G (u_node (endpoint u))).
Proof.
  intros u phi Hkind Hin. eapply expansion_atomic_next;
    [apply expansion_data_spec|now right|exact Hin].
Qed.

Lemma label_atomic_next_iff : forall u phi,
  (nnf_isatomic phi \/ nnf_isjump phi) ->
  (In phi (label u) <-> In phi (t_G (u_node (endpoint u)))).
Proof.
  intros u phi Hkind; split.
  - eapply expansion_atomic_next; [apply expansion_data_spec|exact Hkind].
  - apply endpoint_in_label.
Qed.

(** Worlds denote complete finite expansion blocks, not individual
    propositional steps. Every real or resolved virtual jump is retained. *)
Definition builder : kripke :=
  {| world := uconfig Tl;
     kseq := fun u v => psgu (endpoint u) v;
     val := fun u p => In (var p) (t_G (u_node (endpoint u))) |}.

Lemma builder_world_state : forall u : world builder,
  t_isstate (u_node (endpoint u)) /\ proper (u_node (endpoint u)) /\
    u_node (endpoint u) <=/ l_root Tl.
Proof.
  intro u. split; [apply endpoint_isstate|].
  split; [apply config_proper|apply u_in_root].
Qed.

Lemma builder_transition_spec : forall u v,
  kseq builder u v <->
  u_trail v = u_trail (endpoint u) ++ [u_node (endpoint u)] /\
  (is_child (u_node v) (u_node (endpoint u)) \/
   virtual_step Tl (u_in_root (endpoint u)) (u_node v)).
Proof.
  intros u v; split.
  - intro H; split; [exact (sgu_trail_eq H)|apply (sgu_jump H (endpoint_isstate u))].
  - intros [Ht Hs]. constructor.
    + exact Ht.
    + intro Hno. exfalso. apply Hno, endpoint_isstate.
    + intro; exact Hs.
    + intros c1 c2 bt fs phi E.
      pose proof (endpoint_isstate u) as Hj. rewrite E in Hj; contradiction.
Qed.

Lemma expansion_nonjump_closure : forall u us s, expansion u us s ->
  clos_refl_trans (uconfig Tl) (@nonjump_step Tl) u s.
Proof.
  intros u us s H; induction H.
  - apply rt_refl.
  - eapply rt_trans; [apply rt_step; split; eassumption|exact IHexpansion].
Qed.

Lemma builder_transition_state_step : forall u v,
  kseq builder u v -> state_step u v.
Proof.
  intros u v Hs. exists (endpoint u). split.
  - apply (expansion_nonjump_closure (expansion_data_spec u)).
  - split; [apply endpoint_isstate|exact Hs].
Qed.

Lemma builder_transition_target_core : forall u v,
  kseq builder u v -> core_node (u_node v) (l_root Tl).
Proof.
  intros u v Hs. apply (state_step_target_core (builder_transition_state_step Hs)).
Qed.

Lemma builder_valuation_label : forall u p,
  val builder u p <-> In (var p) (label u).
Proof.
  intros u p. symmetry. apply label_atomic_next_iff. left; exact I.
Qed.

Definition model_next (u : uconfig Tl) : uconfig Tl :=
  proj1_sig (choose_futr gpt (endpoint u)).

Fixpoint model_run (u : uconfig Tl) (n : nat) : uconfig Tl :=
  match n with 0 => u | S k => model_next (model_run u k) end.

Lemma builder_serial : forall u : world builder, exists v, kseq builder u v.
Proof.
  intro u. exists (model_next u). exact (proj2_sig (choose_futr gpt (endpoint u))).
Qed.

Lemma builder_complete : kripke_complete builder.
Proof.
  intro u. exists (model_run u). split; [reflexivity|].
  intro i. exact (proj2_sig (choose_futr gpt (endpoint (model_run u i)))).
Qed.

Lemma builder_anext : forall u v phi,
  In (anext phi) (label u) -> kseq builder u v -> In phi (label v).
Proof.
  intros u v phi Hin Hstep. apply origin_in_label.
  pose proof (label_next_endpoint u (anext phi) I Hin) as Hnext.
  destruct (sgu_jump Hstep (endpoint_isstate u)) as [Hch|Hv].
  - eapply temporary_child_anext; [eapply real_jump_candidate; eauto using config_proper, endpoint_isstate|exact Hnext].
  - destruct (virtual_step_Gamma Hv) as [c [Hc HE]].
    apply (proj2 HE). eapply temporary_child_anext; eauto.
Qed.

Definition witness_next (theta : nnf) (u : uconfig Tl) :=
  eu_choose gpt theta (endpoint u).

Lemma witness_next_valid : forall theta u, kseq builder u (witness_next theta u).
Proof. intros theta u. apply eu_choose_valid. Qed.

Lemma witness_next_label : forall theta u,
  In (enext theta) (label u) -> In theta (label (witness_next theta u)).
Proof.
  intros theta u Hin. apply origin_in_label, eu_chosen_next; [apply endpoint_isstate|].
  apply (label_next_endpoint u (enext theta) I Hin).
Qed.

Lemma builder_enext : forall u phi, In (enext phi) (label u) ->
  exists v, kseq builder u v /\ In phi (label v).
Proof.
  intros u phi Hin. exists (witness_next phi u).
  split; [apply witness_next_valid|now apply witness_next_label].
Qed.

Fixpoint witness_path (theta : nnf) (u : uconfig Tl) (n : nat) : uconfig Tl :=
  match n with 0 => u | S k => witness_next theta (witness_path theta u k) end.

Lemma witness_path_valid : forall theta u, path_reachable (M := builder) (witness_path theta u) u.
Proof. intros theta u; split; [reflexivity|intro n; apply witness_next_valid]. Qed.

(** Flattening preserves every branch. Block lengths are positive, so every
    microstep and every model state has a well-defined position. *)
Lemma block_step : forall u v, ~ t_isjump (u_node u) -> psgu u v ->
  block u = u :: block v /\ endpoint u = endpoint v.
Proof.
  intros u v Hnj Hs. apply (expansion_unique (expansion_data_spec u)).
  econstructor; [exact Hnj|exact Hs|apply expansion_data_spec].
Qed.

Lemma block_state : forall u, t_isjump (u_node u) ->
  block u = [u] /\ endpoint u = u.
Proof.
  intros u Hj. apply (expansion_unique (expansion_data_spec u)). now constructor.
Qed.

Lemma block_length_positive : forall u, 0 < length (block u).
Proof.
  intro u. pose proof (expansion_nonempty (expansion_data_spec u)).
  destruct (block u); simpl in *; [contradiction|lia].
Qed.

Lemma expansion_nth : forall u us s, expansion u us s -> forall k d,
  k < length us ->
  (k = 0 -> nth k us d = u) /\
  (S k = length us -> nth k us d = s) /\
  (S k < length us ->
    ~ t_isjump (u_node (nth k us d)) /\
    psgu (nth k us d) (nth (S k) us d)).
Proof.
  intros u us s H; induction H; intros k d Hk.
  - simpl in Hk. assert (k = 0) by lia. subst k; simpl. repeat split; auto; lia.
  - destruct k as [|k]; simpl in *.
    + split; [auto|]. split.
      * intro E. pose proof (expansion_nonempty H1).
        destruct us; simpl in *; [contradiction|lia].
      * intro Hlt. split; [assumption|].
        destruct (IHexpansion 0 d (ltac:(lia))) as [Hz _].
        rewrite (Hz eq_refl). exact H0.
    + destruct (IHexpansion k d (ltac:(lia))) as [Hz [Hl Hnext]].
      split; [lia|]. split; [intro E; apply Hl; lia|intro E; apply Hnext; lia].
Qed.

Fixpoint path_cut (si : nat -> uconfig Tl) (i : nat) : nat :=
  match i with 0 => 0 | S j => path_cut si j + length (block (si j)) end.

Lemma path_cut_strict : forall si i, path_cut si i < path_cut si (S i).
Proof. intros si i. simpl. pose proof (block_length_positive (si i)); lia. Qed.

Lemma path_cut_mono : forall si i j, i <= j -> path_cut si i <= path_cut si j.
Proof.
  intros si i j Hij; induction Hij; [lia|].
  pose proof (path_cut_strict si m); lia.
Qed.

Lemma locate_block : forall si n,
  {i : nat | path_cut si i <= n < path_cut si (S i)}.
Proof.
  intros si n; induction n as [|n [i [Hi Hj]]].
  - exists 0. simpl. pose proof (block_length_positive (si 0)); lia.
  - destruct (lt_dec (S n) (path_cut si (S i))) as [Hlt|Hlt].
    + exists i; lia.
    + exists (S i). pose proof (path_cut_strict si (S i)); lia.
Defined.

Definition block_index si n := proj1_sig (locate_block si n).
Definition flat_run si n : uconfig Tl :=
  let i := block_index si n in
  nth (n - path_cut si i) (block (si i)) (si i).

Lemma block_index_spec : forall si n,
  path_cut si (block_index si n) <= n < path_cut si (S (block_index si n)).
Proof. intros si n; exact (proj2_sig (locate_block si n)). Qed.

Lemma block_index_unique : forall si n i,
  path_cut si i <= n < path_cut si (S i) -> block_index si n = i.
Proof.
  intros si n i Hi. pose proof (block_index_spec si n) as Hj.
  destruct (Nat.lt_trichotomy (block_index si n) i) as [Hlt|[Heq|Hlt]]; auto.
  - pose proof (path_cut_mono si Hlt); lia.
  - pose proof (path_cut_mono si Hlt); lia.
Qed.

Lemma flat_run_at : forall si i k, k < length (block (si i)) ->
  flat_run si (path_cut si i + k) = nth k (block (si i)) (si i).
Proof.
  intros si i k Hk. unfold flat_run.
  rewrite (block_index_unique si (n := path_cut si i + k) i) by (simpl; lia).
  replace (path_cut si i + k - path_cut si i) with k by lia. reflexivity.
Qed.

Lemma flat_run_start : forall si i, flat_run si (path_cut si i) = si i.
Proof.
  intros si i. replace (path_cut si i) with (path_cut si i + 0) at 1 by lia.
  rewrite flat_run_at by apply block_length_positive.
  exact (proj1 (expansion_nth (expansion_data_spec (si i)) (k := 0) (si i) (block_length_positive (si i))) eq_refl).
Qed.

Lemma flat_run_step : forall si,
  (forall i, kseq builder (si i) (si (S i))) -> forall n,
  psgu (flat_run si n) (flat_run si (S n)) /\
  (t_isjump (u_node (flat_run si n)) ->
    flat_run si n = endpoint (si (block_index si n)) /\
    flat_run si (S n) = si (S (block_index si n))).
Proof.
  intros si Hsi n. set (i := block_index si n).
  pose proof (block_index_spec si n) as Hb. fold i in Hb.
  set (k := n - path_cut si i).
  assert (Hn : n = path_cut si i + k) by (unfold k; lia).
  assert (Hk : k < length (block (si i))) by (simpl in Hb; lia).
  destruct (expansion_nth (expansion_data_spec (si i)) (k := k) (si i) Hk) as [_ [Hlast Hnext]].
  destruct (lt_dec (S k) (length (block (si i)))) as [Hlt|Hlt].
  - assert (Hs : S n = path_cut si i + S k) by lia.
    rewrite Hs, Hn, !flat_run_at by assumption.
    destruct (Hnext Hlt); split; [assumption|contradiction].
  - assert (Heq : S k = length (block (si i))) by lia.
    assert (Hs : S n = path_cut si (S i)) by (simpl; lia).
    rewrite Hs, flat_run_start. rewrite Hn, flat_run_at by assumption. rewrite Hlast by assumption. split; [apply Hsi|intro; split; reflexivity].
Qed.

Lemma flat_run_valid : forall si,
  (forall i, kseq builder (si i) (si (S i))) -> valid_run (flat_run si).
Proof. intros si Hsi n. exact (proj1 (flat_run_step si Hsi n)). Qed.

(** Every model path lifts, with the same initial configuration. In particular,
    fairness is derived from the stored trail, not imposed on model paths. *)
Lemma builder_path_lift : forall u si,
  path_reachable (M := builder) si u -> run_from u (flat_run si).
Proof.
  intros u si [Hstart Hsteps]. split.
  - change (flat_run si (path_cut si 0) = u).
    rewrite flat_run_start. exact Hstart.
  - now apply flat_run_valid.
Qed.

Lemma builder_path_fair : forall u si c1 c2 bt fs xi,
  path_reachable (M := builder) si u ->
  recurring (flat_run si) (talt c1 c2 bt fs xi) ->
  recurring (flat_run si) c1 /\ recurring (flat_run si) c2.
Proof.
  intros u si c1 c2 bt fs xi Hpath Hrec.
  exact (infinite_alt_fairness (proj2 (builder_path_lift Hpath)) Hrec).
Qed.

Lemma flat_run_label : forall si n phi,
  In phi (t_G (u_node (flat_run si n))) -> In phi (label (si (block_index si n))).
Proof.
  intros si n phi Hin. unfold label, block_label. apply in_flat_map.
  exists (flat_run si n). split; [|exact Hin].
  unfold flat_run. apply nth_In.
  pose proof (block_index_spec si n). simpl in H. lia.
Qed.

Lemma label_on_flat_run : forall si i phi, In phi (label (si i)) ->
  exists n, path_cut si i <= n < path_cut si (S i) /\
    In phi (t_G (u_node (flat_run si n))).
Proof.
  intros si i phi Hin. unfold label, block_label in Hin.
  apply in_flat_map in Hin. destruct Hin as [u [Hu Hphi]].
  apply In_nth with (d := si i) in Hu. destruct Hu as [k [Hk Heq]].
  exists (path_cut si i + k). split; [simpl; lia|].
  rewrite flat_run_at by assumption. now rewrite Heq.
Qed.

Lemma flat_witness_selected : forall theta u,
  eu_selected gpt theta (flat_run (witness_path theta u)).
Proof.
  intros theta u n.
  pose proof (proj2 (witness_path_valid theta u)) as Hv.
  destruct (flat_run_step (witness_path theta u) Hv n) as [Hs Hj].
  destruct (t_isstate_dec (u_node (flat_run (witness_path theta u) n))) as [Hjump|Hnj].
  - destruct (Hj Hjump) as [E1 E2]. rewrite E1, E2. reflexivity.
  - apply (nonjump_deterministic Hnj Hs). apply eu_choose_valid.
Qed.

Lemma builder_witness_path_lift : forall theta u,
  run_from u (flat_run (witness_path theta u)) /\
  eu_selected gpt theta (flat_run (witness_path theta u)).
Proof.
  intros theta u. split.
  - apply builder_path_lift, witness_path_valid.
  - apply flat_witness_selected.
Qed.

Lemma label_au_fulfilment : forall u phi psi,
  In (aunt phi psi) (label u) -> forall si,
  path_reachable (M := builder) si u -> exists k, In psi (label (si k)).
Proof.
  intros u phi psi Hin si Hpath.
  pose proof (proj2 (builder_path_lift Hpath)) as Hvalid.
  rewrite <- (proj1 Hpath) in Hin.
  destruct (label_on_flat_run si 0 (aunt phi psi) Hin) as [n [_ Hn]].
  destruct (au_fulfilment gpt Hvalid n phi psi Hn) as [k [_ Hk]].
  exists (block_index si k). now apply flat_run_label.
Qed.

Lemma label_eu_fulfilment : forall u phi psi,
  In (eunt phi psi) (label u) ->
  exists k, In psi (label (witness_path (eunt phi psi) u k)).
Proof.
  intros u phi psi Hin.
  destruct (builder_witness_path_lift (eunt phi psi) u) as [[_ Hvalid] Hselected].
  change (In (eunt phi psi) (label (witness_path (eunt phi psi) u 0))) in Hin.
  destruct (label_on_flat_run (witness_path (eunt phi psi) u) 0 (eunt phi psi) Hin) as [n [_ Hn]].
  destruct (eu_selected_fulfilment Hvalid Hselected n Hn) as [k [_ Hk]].
  exists (block_index (witness_path (eunt phi psi) u) k). now apply flat_run_label.
Qed.

(** Eventual appearance alone is insufficient for until. These lemmas also
    retain the left operand at every earlier temporal state. *)
Lemma label_until_unfold : forall b u phi psi,
  In (until_formula b phi psi) (label u) ->
  In psi (label u) \/
  (In phi (label u) /\ In (until_next b (until_formula b phi psi)) (label u)).
Proof.
  intros b u phi psi Hin; destruct b; simpl in *.
  - destruct (htk_beta (label_prehintikka u) (aunt phi psi) I Hin) as [Hpsi|Hboth];
      [now left|right].
    exact (htk_alpha (label_prehintikka u) (and phi (anext (aunt phi psi))) I Hboth).
  - destruct (htk_beta (label_prehintikka u) (eunt phi psi) I Hin) as [Hpsi|Hboth];
      [now left|right].
    exact (htk_alpha (label_prehintikka u) (and phi (enext (eunt phi psi))) I Hboth).
Qed.

Lemma until_label_prefix : forall (si : nat -> uconfig Tl) theta phi psi,
  In theta (label (si 0)) ->
  (forall i, In theta (label (si i)) -> ~ In psi (label (si i)) ->
    In phi (label (si i)) /\ In theta (label (si (S i)))) ->
  (exists k, In psi (label (si k))) ->
  exists k, In psi (label (si k)) /\ forall i, i < k -> In phi (label (si i)).
Proof.
  intros si theta phi psi Hstart Hstep Hsome.
  destruct (least_nat_witness (fun k => In psi (label (si k))) Hsome) as [k [Hk Hleast]].
  assert (Hno : forall i, i < k -> ~ In psi (label (si i))).
  { intros i Hi Hpsi. specialize (Hleast i Hpsi); lia. }
  assert (Hp : forall i, i <= k -> In theta (label (si i))).
  { induction i as [|i IH]; intros Hi; [exact Hstart|].
    exact (proj2 (Hstep i (IH (ltac:(lia))) (Hno i (ltac:(lia))))). }
  exists k. split; [assumption|]. intros i Hi.
  exact (proj1 (Hstep i (Hp i (ltac:(lia))) (Hno i Hi))).
Qed.

Lemma label_eu_path : forall u phi psi, In (eunt phi psi) (label u) ->
  exists k, In psi (label (witness_path (eunt phi psi) u k)) /\
    forall i, i < k -> In phi (label (witness_path (eunt phi psi) u i)).
Proof.
  intros u phi psi Hin. apply (until_label_prefix (witness_path (eunt phi psi) u) (eunt phi psi) phi psi).
  - exact Hin.
  - intros i Hi Hno.
    destruct (label_until_unfold false (witness_path (eunt phi psi) u i) phi psi Hi)
      as [Hpsi|[Hphi Hnext]]; [contradiction|].
    split; [exact Hphi|]. apply witness_next_label. exact Hnext.
  - now apply label_eu_fulfilment.
Qed.

Lemma label_au_path : forall u phi psi, In (aunt phi psi) (label u) ->
  forall si, path_reachable (M := builder) si u ->
  exists k, In psi (label (si k)) /\ forall i, i < k -> In phi (label (si i)).
Proof.
  intros u phi psi Hin si Hpath.
  apply (until_label_prefix si (aunt phi psi) phi psi).
  - now rewrite (proj1 Hpath).
  - intros i Hi Hno.
    destruct (label_until_unfold true (si i) phi psi Hi) as [Hpsi|[Hphi Hnext]];
      [contradiction|]. split; [exact Hphi|].
    eapply builder_anext; [exact Hnext|apply (proj2 Hpath)].
  - eapply label_au_fulfilment; eauto.
Qed.

Definition before_formula (b : bool) (phi psi : nnf) :=
  if b then abef phi psi else ebef phi psi.

Lemma label_before_unfold : forall b u phi psi,
  In (before_formula b phi psi) (label u) ->
  In (neg_nnf psi) (label u) /\
  (In phi (label u) \/ In (until_next b (before_formula b phi psi)) (label u)).
Proof.
  intros b u phi psi Hin; destruct b; simpl in *.
  - destruct (htk_alpha (label_prehintikka u) (abef phi psi) I Hin) as [Hneg Hor].
    split; [exact Hneg|].
    exact (htk_beta (label_prehintikka u) (or phi (anext (abef phi psi))) I Hor).
  - destruct (htk_alpha (label_prehintikka u) (ebef phi psi) I Hin) as [Hneg Hor].
    split; [exact Hneg|].
    exact (htk_beta (label_prehintikka u) (or phi (enext (ebef phi psi))) I Hor).
Qed.

Lemma before_label_prefix : forall (si : nat -> uconfig Tl) theta phi psi,
  In theta (label (si 0)) ->
  (forall i, In theta (label (si i)) ->
    In (neg_nnf psi) (label (si i)) /\
    (In phi (label (si i)) \/ In theta (label (si (S i))))) ->
  forall k, In (neg_nnf psi) (label (si k)) \/
    exists i, i < k /\ In phi (label (si i)).
Proof.
  intros si theta phi psi Hstart Hstep.
  assert (H : forall k, In theta (label (si k)) \/
    exists i, i < k /\ In phi (label (si i))).
  { induction k as [|k [Hk|[i [Hi Hphi]]]].
    - now left.
    - destruct (proj2 (Hstep k Hk)) as [Hphi|Hnext].
      + right. exists k; split; [lia|assumption].
      + now left.
    - right. exists i; split; [lia|assumption]. }
  intro k. destruct (H k) as [Hk|Hk]; [left; exact (proj1 (Hstep k Hk))|now right].
Qed.

Lemma label_ebef_path : forall u phi psi, In (ebef phi psi) (label u) ->
  forall k, In (neg_nnf psi) (label (witness_path (ebef phi psi) u k)) \/
    exists i, i < k /\ In phi (label (witness_path (ebef phi psi) u i)).
Proof.
  intros u phi psi Hin. apply (before_label_prefix (witness_path (ebef phi psi) u) (ebef phi psi) phi psi).
  - exact Hin.
  - intros i Hi. destruct (label_before_unfold false _ _ _ Hi) as [Hneg [Hphi|Hnext]].
    + split; [exact Hneg|now left].
    + split; [exact Hneg|right; now apply witness_next_label].
Qed.

Lemma label_abef_path : forall u phi psi, In (abef phi psi) (label u) ->
  forall si, path_reachable (M := builder) si u ->
  forall k, In (neg_nnf psi) (label (si k)) \/
    exists i, i < k /\ In phi (label (si i)).
Proof.
  intros u phi psi Hin si Hpath. apply (before_label_prefix si (abef phi psi) phi psi).
  - now rewrite (proj1 Hpath).
  - intros i Hi. destruct (label_before_unfold true _ _ _ Hi) as [Hneg [Hphi|Hnext]].
    + split; [exact Hneg|now left].
    + split; [exact Hneg|right]. eapply builder_anext; [exact Hnext|apply (proj2 Hpath)].
Qed.

Theorem truth_lemma : forall (u : world builder) phi,
  In phi (label u) -> force builder u phi.
Proof.
  intros u phi; revert u.
  induction phi as [phi IH] using (well_founded_induction
    (wf_inverse_image _ _ _ nnf_size Nat.lt_wf_0)).
  intros u Hin. destruct phi as [p|p|phi psi|phi psi|phi psi|phi psi|phi psi|phi psi|phi|phi].
  - apply (proj1 (label_atomic_next_iff u (var p) (or_introl I))). exact Hin.
  - simpl. intro Hp. apply (htk_no_contra (label_prehintikka u) p); [|exact Hin].
    apply endpoint_in_label. exact Hp.
  - destruct (htk_alpha (label_prehintikka u) (and phi psi) I Hin) as [Hp Hq].
    split; apply IH; simpl; try lia; assumption.
  - destruct (htk_beta (label_prehintikka u) (or phi psi) I Hin) as [Hp|Hq];
      [left|right]; apply IH; simpl; try lia; assumption.
  - exists (witness_path (ebef phi psi) u). split; [apply witness_path_valid|].
    intros k Hpsi. destruct (label_ebef_path u phi psi Hin k) as [Hneg|[i [Hi Hphi]]].
    + exfalso. apply (force_neg_not builder (phi := psi) (w := witness_path (ebef phi psi) u k)).
      * apply IH; [rewrite size_neg_eq_size; simpl; lia|exact Hneg].
      * exact Hpsi.
    + exists i. split; [exact Hi|]. apply IH; [simpl; lia|exact Hphi].
  - destruct (label_eu_path u phi psi Hin) as [k [Hpsi Hphi]].
    exists (witness_path (eunt phi psi) u). split; [apply witness_path_valid|].
    exists k. split.
    + apply IH; [simpl; lia|exact Hpsi].
    + intros i Hi. apply IH; [simpl; lia|now apply Hphi].
  - intros si Hpath k Hpsi.
    destruct (label_abef_path phi psi Hin Hpath k) as [Hneg|[i [Hi Hphi]]].
    + exfalso. apply (force_neg_not builder (phi := psi) (w := si k)).
      * apply IH; [rewrite size_neg_eq_size; simpl; lia|exact Hneg].
      * exact Hpsi.
    + exists i. split; [exact Hi|]. apply IH; [simpl; lia|exact Hphi].
  - intros si Hpath. destruct (label_au_path phi psi Hin Hpath) as [k [Hpsi Hphi]].
    exists k. split.
    + apply IH; [simpl; lia|exact Hpsi].
    + intros i Hi. apply IH; [simpl; lia|now apply Hphi].
  - destruct (builder_enext u phi Hin) as [v [Hs Hphi]].
    exists v. split; [exact Hs|]. apply IH; [simpl; lia|exact Hphi].
  - intros v Hs. apply IH; [simpl; lia|]. eapply builder_anext; eauto.
Qed.

Theorem root_satisfied : sat builder (root_config Tl) (t_G (l_root Tl)).
Proof.
  intros phi Hin. apply truth_lemma, origin_in_label. exact Hin.
Qed.

Theorem model_existence : satable (t_G (l_root Tl)).
Proof.
  exists builder, (root_config Tl). split; [apply builder_complete|apply root_satisfied].
Qed.

End ModelConstruction.

(* Keep the public calling convention used by tableau.v. *)
Arguments model_existence Tl gpt : clear implicits.
