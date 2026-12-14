From LTLTab Require Import utils nnf closure seqt semantics ptree proper size traverse.
From LTLTab Require Import au_choice.
From Stdlib Require Import List String Program.Wf.
Import ListNotations.
Set Implicit Arguments.

(** Public rule interface. Proof-object construction lives in traverse.v.
    No recursive solver is defined here. In particular AU pending is a
    distinct result and never coerced to Open or Closed. *)
Definition alpha_rule := @covered_alpha_rule.
Definition beta_rule := @covered_beta_rule.
Definition jump_rule := @covered_state_jump_rule.

Definition beta1_rule s (Hwf : well_formed_seqt s) phi
  (Hb : nnf_isbeta phi) (Hin : In phi (s_G s))
  (first : covered_open_info (beta1_child phi s))
  (closed_second : unsatable (s_G (beta2_child phi s))) : covered_status s :=
  covered_open (@covered_beta_single_open true s Hwf phi Hb Hin first closed_second).

Definition beta2_rule s (Hwf : well_formed_seqt s) phi
  (Hb : nnf_isbeta phi) (Hin : In phi (s_G s))
  (closed_first : unsatable (s_G (beta1_child phi s)))
  (second : covered_status (beta2_child phi s)) : covered_status s :=
  @covered_beta_rule s Hwf phi Hb Hin (covered_closed closed_first) second.

Definition contra_rule s p
  (H : In (var p) (s_G s) /\ In (neg p) (s_G s)) : covered_status s :=
  covered_closed (unsat_contra H).

Inductive rule_request (s : doseqt) : Type :=
| request_contra : forall p,
    In (var p) (s_G s) /\ In (neg p) (s_G s) -> rule_request s
| request_alpha : forall phi,
    nnf_isalpha phi -> In phi (s_G s) -> rule_request s
| request_beta : forall phi,
    nnf_isbeta phi -> In phi (s_G s) -> rule_request s
| request_jump : state_conditions s -> rule_request s.
Arguments request_contra {s} p _.
Arguments request_alpha {s} phi _ _.
Arguments request_beta {s} phi _ _.
Arguments request_jump {s} _.

Definition select_rule (s : doseqt) : rule_request s.
Proof.
  destruct (get_contra (s_G s)) as [[p Hp]|Hcontra].
  - exact (@request_contra s p Hp).
  - destruct (get_alpha_seqt s) as [[phi [Hin Ha]]|Halpha].
    + exact (@request_alpha s phi Ha Hin).
    + destruct (get_beta_seqt s) as [[phi [Hin Hb]]|Hbeta].
      * exact (@request_beta s phi Hb Hin).
      * exact (@request_jump s (Build_state_conditions s Hcontra Halpha Hbeta)).
Defined.

Definition request_children s (r : rule_request s) : list doseqt :=
  match r with
  | request_contra _ _ => []
  | request_alpha phi _ _ => [alpha_child phi s]
  | request_beta phi _ _ => [beta1_child phi s; beta2_child phi s]
  | request_jump _ => jump_child s
  end.

Theorem request_children_well_formed : forall s (r : rule_request s),
  well_formed_seqt s -> Forall well_formed_seqt (request_children r).
Proof.
  intros s r Hwf. destruct r; simpl.
  - constructor.
  - constructor; [eapply alpha_child_well_formed; eauto|constructor].
  - constructor; [eapply beta1_child_well_formed; eauto|].
    constructor; [eapply beta2_child_well_formed; eauto|constructor].
  - apply Forall_forall. intros c Hc. eapply jump_child_well_formed; eauto.
Qed.

Theorem request_children_decrease : forall s (r : rule_request s),
  regular s -> Forall (fun c => MR lexnat2 seqt_size c s) (request_children r).
Proof.
  intros s r Hreg. destruct r; simpl.
  - constructor.
  - constructor; [now apply alpha_child_decr_size|constructor].
  - constructor; [now apply beta1_child_decr_size|].
    constructor; [now apply beta2_child_decr_size|constructor].
  - exact (@jump_children_decr_size (exist _ s Hreg)).
Qed.

Definition covered_results_head s ss (rs : covered_child_results (s :: ss)) : covered_status s :=
  match rs in covered_child_results xs return
    match xs with [] => unit | s' :: _ => covered_status s' end with
  | covered_results_nil => tt
  | covered_results_cons r _ => r
  end.

Definition covered_results_tail s ss (rs : covered_child_results (s :: ss)) : covered_child_results ss :=
  match rs in covered_child_results xs return
    match xs with [] => unit | _ :: ss' => covered_child_results ss' end with
  | covered_results_nil => tt
  | covered_results_cons _ rest => rest
  end.

Definition rule_outcome s := (covered_status s + au_pending_jump s)%type.

Definition execute_rule s (Hwf : well_formed_seqt s) (r : rule_request s) :
  covered_child_results (request_children r) -> rule_outcome s.
Proof.
  destruct r as [p Hp|phi Ha Hin|phi Hb Hin|Hsc]; simpl; intro answers.
  - left. exact (@contra_rule s p Hp).
  - left. exact (@covered_alpha_rule s Hwf phi Ha Hin (covered_results_head answers)).
  - left. exact (@covered_beta_rule s Hwf phi Hb Hin
      (covered_results_head answers) (covered_results_head (covered_results_tail answers))).
  - exact (@covered_state_jump_rule s Hwf Hsc answers).
Defined.

(** The caller supplies recursive answers; the interface neither recurses
    nor assumes that pending AU certificates can be discharged. *)
Definition apply_selected_rule s (Hwf : well_formed_seqt s) :=
  @execute_rule s Hwf (select_rule s).

Theorem execute_rule_closed_sound : forall s Hwf r answers Hu,
  @execute_rule s Hwf r answers = inl (covered_closed Hu) -> unsatable (s_G s).
Proof. intros s Hwf r answers Hu _. exact Hu. Qed.

Theorem execute_rule_pending_has_large_au : forall s Hwf r answers pending,
  @execute_rule s Hwf r answers = inr pending ->
  exists c phi psi n,
    In c (@marked_children s df_nnf (proj1_sig (proj1_sig pending))) /\
    In (aunt phi psi) (t_G c) /\ In (aunt phi psi,n) (t_uev c) /\
    List.length (s_H s) < n.
Proof. intros s Hwf r answers pending _. apply au_pending_jump_has_large_au. Qed.

Definition initial_sequent (G : list nnf) : doseqt :=
  {| s_G := G; s_H := []; s_R := G |}.

Lemma initial_sequent_well_formed : forall G, well_formed_seqt (initial_sequent G).
Proof.
  intro G. constructor; [constructor|exact I]; simpl.
  - constructor.
  - apply incl_cl_list_self.
  - intros h Hh. contradiction.
Qed.

Definition initial_status_upgrade G (r : covered_status (initial_sequent G)) :
  status (initial_sequent G) := @covered_status_to_status (initial_sequent G) eq_refl r.

Definition initial_open_tree G (r : covered_open_info (initial_sequent G)) :
  {Tl : ltree | gproper (l_root Tl) /\ t_dose (l_root Tl) = initial_sequent G} :=
  @covered_open_to_ltree (initial_sequent G) eq_refl r.

Lemma initial_open_model : forall G,
  covered_open_info (initial_sequent G) -> satable G.
Proof. intros G r. exact (@covered_open_model_existence (initial_sequent G) eq_refl r). Qed.

(** A finite serial tableau for a state with no next obligations. Its empty
    successor blocks against the entry just pushed for that same successor. *)
Definition serial_leaf_sequent (R : list nnf) : doseqt :=
  {| s_G := []; s_H := [([],1)]; s_R := R |}.

Lemma serial_leaf_well_formed : forall R, well_formed_seqt (serial_leaf_sequent R).
Proof.
  intro R. constructor.
  - constructor; simpl.
    + constructor; [intro H; inversion H|constructor].
    + intros phi H. contradiction.
    + intros h [<-|H]; [intros phi Hphi; contradiction|contradiction].
  - simpl. auto.
Qed.

Lemma serial_leaf_state : forall R, state_conditions (serial_leaf_sequent R).
Proof. intro R. constructor; intros phi H; contradiction. Qed.

Lemma serial_leaf_children : forall R, jump_child (serial_leaf_sequent R) = [].
Proof.
  intro R. unfold jump_child, temporary_jump_child, jump_child_blocked.
  cbn [serial_leaf_sequent s_G unenext unanext filter].
  destruct (get_blocker_G [] (serial_leaf_sequent R)) as [Hb|Hno].
  - reflexivity.
  - exfalso. apply Hno. constructor. apply eqset_refl.
Qed.

Definition serial_leaf_node R := jump_node (serial_leaf_sequent R) [] df_nnf.

Lemma serial_leaf_gproper : forall R, gproper (serial_leaf_node R).
Proof.
  intro R. apply gproper_parent.
  - apply jump_node_proper_state; [apply serial_leaf_well_formed|apply serial_leaf_state|symmetry; apply serial_leaf_children|reflexivity].
  - intros c H. contradiction.
Qed.

Definition serial_leaf_filler R : local_filler (serial_leaf_node R) :=
  @local_filler_jump (serial_leaf_sequent R) [] df_nnf (serial_leaf_well_formed R)
    (eq_sym (serial_leaf_children R)) (Forall_nil _) (fun c H => False_rect _ H).

Lemma literals_have_no_next : forall G,
  (forall phi, In phi G -> nnf_isatomic phi) -> unenext G = [] /\ unanext G = [].
Proof.
  induction G as [|phi G IH]; intros H; [now split|].
  assert (Hphi : nnf_isatomic phi) by (apply H; now left).
  assert (Htail : forall psi, In psi G -> nnf_isatomic psi) by (intros psi Hin; apply H; now right).
  destruct phi; try contradiction; exact (IH Htail).
Qed.

Lemma literal_state_conditions : forall s,
  (forall phi, In phi (s_G s) -> nnf_isatomic phi) ->
  (forall p, In (var p) (s_G s) -> ~ In (neg p) (s_G s)) -> state_conditions s.
Proof.
  intros s Hlit Hcontra. constructor; [exact Hcontra| |];
    intros phi Hphi; specialize (Hlit phi Hphi); destruct phi; simpl in *; tauto.
Qed.

Definition initial_literal_open G
  (Hlit : forall phi, In phi G -> nnf_isatomic phi)
  (Hcontra : forall p, In (var p) G -> ~ In (neg p) G) :
  covered_open_info (initial_sequent G).
Proof.
  destruct (@literals_have_no_next G Hlit) as [HE HA].
  apply (@covered_state_jump_open (initial_sequent G) [serial_leaf_node G]
    (initial_sequent_well_formed G) (@literal_state_conditions (initial_sequent G) Hlit Hcontra)).
  - unfold jump_child, temporary_jump_child. simpl. rewrite HE, HA. reflexivity.
  - constructor; [apply serial_leaf_gproper|constructor].
  - intros c H. assert (E : c = serial_leaf_node G) by (destruct H as [E|H]; [symmetry; exact E|contradiction]).
    subst c. exact (@serial_leaf_filler G).
  - constructor; [apply beta_coverage_jump; constructor|constructor].
  - reflexivity.
Defined.

Definition initial_empty_open : covered_open_info (initial_sequent []) :=
  @initial_literal_open [] (fun phi H => False_rect _ H)
    (fun p H => False_rect _ H).

Definition initial_empty_global_status : status (initial_sequent []) :=
  initial_status_upgrade (covered_open initial_empty_open).

Definition initial_empty_global_tree :
  {Tl : ltree | gproper (l_root Tl) /\ t_dose (l_root Tl) = initial_sequent []} :=
  initial_open_tree initial_empty_open.

Lemma initial_empty_model : satable [].
Proof. exact (initial_open_model initial_empty_open). Qed.

(** Conditional rule composition, not a recursive solver. The path premise
    remains a visible argument; no choice principle is imported or assumed.
    The default execute_rule still returns an AU pending certificate. *)
Definition execute_rule_with_paths (LP : subset_path_lifting) s
  (Hwf : well_formed_seqt s) (r : rule_request s)
  (answers : covered_child_results (request_children r)) : covered_status s :=
  match @execute_rule s Hwf r answers with
  | inl result => result
  | inr pending => covered_closed
      (@covered_marked_closes_assuming_paths LP s df_nnf (proj1_sig pending) Hwf)
  end.

Definition execute_initial_rule_with_paths (LP : subset_path_lifting) G
  (r : rule_request (initial_sequent G))
  (answers : covered_child_results (request_children r)) : status (initial_sequent G) :=
  @initial_status_upgrade G
    (@execute_rule_with_paths LP (initial_sequent G) (initial_sequent_well_formed G) r answers).

Lemma execute_rule_with_paths_preserves_result : forall LP s Hwf r answers result,
  @execute_rule s Hwf r answers = inl result ->
  @execute_rule_with_paths LP s Hwf r answers = result.
Proof.
  intros LP s Hwf r answers result H. unfold execute_rule_with_paths. now rewrite H.
Qed.

(** The experimental total interface has the explicit logical dependency
    au_choice.ctl_dependent_choice. The pre-choice interface above remains
    available and retains pending rather than silently assuming closure. *)
Definition execute_rule_dc := @execute_rule_with_paths au_dc_paths.
Definition execute_initial_rule_dc := @execute_initial_rule_with_paths au_dc_paths.
