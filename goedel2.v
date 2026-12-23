(** * goedel2: the checker is sound, and Goedel's second incompleteness theorem. *)
From Stdlib Require Import Arith Lia.
From Goedel Require Import core halting formulas goedel1 checker.

Lemma chk_Lf : chk @ Lf ==> top.
Proof. apply Z_unfold. fold chk. generalize chk equal. intros s eq. unfold chk_body, top, fEq, tt. run. Qed.

(** ** Soundness: every value of chk holds *)
Fixpoint size (t : Combination) : nat :=
  match t with Lf => 1 | Sm a => S (size a) | Fk a b => S (size a + size b) end.
Lemma Hit_sem : forall s e w, e ==> w -> (holds (fHit s e) <-> exists p, s @ p ==> w).
Proof.
  intros s e w He. cbn. split.
  - intros [p [v [H1 H2]]]. exists p. rewrite (eval_deterministic _ _ He _ H2). exact H1.
  - intros [p H]. exists p, w. auto.
Qed.
Lemma rule_ex : forall c w, rule chk c w -> exists c, chk @ c ==> w.
Proof.
  intros c w H. destruct (eqc w top) eqn:E.
  - apply eqc_iff in E. subst. exists Lf. apply chk_Lf.
  - exists c. apply chk_rule; [exact H|]. intros ->. rewrite eqc_refl in E. discriminate E.
Qed.
Theorem chk_sound : sound chk.
Proof.
  assert (P : forall a, holds (Pr chk a) <-> exists p, chk @ p ==> a) by (intros a; apply Hit_sem, eval_val).
  assert (D1 : forall p a, chk @ p ==> a -> chk @ cert 3 p ==> Pr chk a).
  { intros. apply chk_rule; [constructor; assumption|discriminate]. }
  intros c. remember (size c) as k eqn:Ek. revert c Ek. induction k as [k IH] using lt_wf_ind.
  intros c -> w H. apply chk_inv in H. inversion H; subst; clear H.
  - exact top_holds.
  - cbn; auto.
  - cbn; auto.
  - match goal with Hp : chk @ ?p ==> fImp ?a w, Hq : chk @ ?q ==> ?a |- _ =>
      refine (IH _ _ p eq_refl _ Hp (IH _ _ q eq_refl _ Hq)); cbn; lia end.
  - apply P. eauto.
  - change (holds (Pr chk (fImp a b)) -> holds (Pr chk a) -> holds (Pr chk b)).
    rewrite !P. intros [p Hp] [q Hq]. exact (rule_ex _ _ (r_MP _ _ _ _ _ Hp Hq)).
  - change (holds (Pr chk a) -> holds (Pr chk (Pr chk a))).
    rewrite !P. intros [p Hp]. eauto.
  - change (holds (fHit chk (f @ u)) -> holds (Pr chk w0)).
    rewrite P, (Hit_sem chk (f @ u) w0) by assumption. auto.
  - change (holds (Pr chk w0) -> holds (fHit chk (f @ u))).
    rewrite P, (Hit_sem chk (f @ u) w0) by assumption. auto.
Qed.

(** ** Goedel II, for any consistent checker that follows the rules, applied to itself *)
Definition reflective (ch : Combination) : Prop := forall c w, rule ch c w -> exists p, ch @ p ==> w.
Definition consistency (ch : Combination) : Combination := fImp (Pr ch bot) bot.
Notation "a '~>' b" := (fImp a b) (at level 61, right associativity).

Section Any_checker.
Variable ch : Combination.
Hypothesis R : reflective ch.
Notation "'[' f ']'" := (Pr ch f) (at level 0).
Definition thm (f : Combination) : Prop := exists c, ch @ c ==> f.
Lemma mp : forall a b, thm (a ~> b) -> thm a -> thm b.
Proof. intros a b [p Hp] [q Hq]. exact (R _ _ (r_MP _ _ _ _ _ Hp Hq)). Qed.
Lemma dist : forall a b c, thm (a ~> b ~> c) -> thm (a ~> b) -> thm (a ~> c).
Proof. intros a b c H1 H2. exact (mp _ _ (mp _ _ (R _ _ (r_S _ a b c)) H1) H2). Qed.
Lemma syl : forall a b c, thm (a ~> b) -> thm (b ~> c) -> thm (a ~> c).
Proof. intros a b c H1 H2. exact (dist _ _ _ (mp _ _ (R _ _ (r_K _ (b ~> c) a)) H2) H1). Qed.
Lemma contra : forall a b c, thm (a ~> b) -> thm ((b ~> c) ~> (a ~> c)).
Proof.
  intros a b c H. apply (dist _ (a ~> b)).
  - exact (syl _ _ _ (R _ _ (r_K _ (b ~> c) a)) (R _ _ (r_S _ a b c))).
  - exact (mp _ _ (R _ _ (r_K _ _ _)) H).
Qed.
Lemma nec : forall a, thm a -> thm [a].
Proof. intros a [p Hp]. exact (R _ _ (r_D1 _ _ _ Hp)). Qed.
Theorem reflective_self_aware : self_aware ch.
Proof.
  intros p f u v Hp He. exact (mp _ _ (R _ _ (r_run' ch f u v He)) (nec _ (ex_intro _ p Hp))).
Qed.
(** [ch] is consistent exactly when it does not hit [bot]. *)
Theorem consistent_iff : consistent ch <-> forall p, ~ ch @ p ==> bot.
Proof.
  split.
  - intros K p Hp. destruct (mp _ _ (R _ _ (r_K _ bot bot)) (ex_intro _ p Hp)) as [q Hq].
    exact (K _ _ _ (conj Hp Hq)).
  - intros N A u v [Hu Hv]. destruct (mp _ _ (ex_intro _ v Hv) (ex_intro _ u Hu)) as [p Hp]. exact (N p Hp).
Qed.
Theorem goedel2 : consistent ch -> forall p, ~ ch @ p ==> consistency ch.
Proof.
  intros K c Con. pose proof (ex_intro _ c Con : thm ([bot] ~> bot)) as C. clear Con.
  set (g := G ch).
  pose proof (R _ _ (r_run ch (goedel1 ch) (goedel1 ch) g (goedel1_eval ch))) as R1.
  pose proof (R _ _ (r_run' ch (goedel1 ch) (goedel1 ch) g (goedel1_eval ch))) as R2.
  assert (Dg1 : thm (g ~> [g] ~> bot)) by exact (contra _ _ bot R2).
  assert (Dg2 : thm (([g] ~> bot) ~> g)) by exact (contra _ _ bot R1).
  assert (D2 : forall a b, thm ([a ~> b] ~> [a] ~> [b])) by (intros; eapply R, r_D2).
  assert (D3 : thm ([g] ~> [[g]])) by (eapply R, r_D3).
  pose proof (mp _ _ (D2 _ _) (nec _ Dg1)) as H1.            (* [g] ~> [[g] ~> bot] *)
  pose proof (dist _ _ _ (syl _ _ _ H1 (D2 _ _)) D3) as H2.  (* [g] ~> [bot] *)
  pose proof (mp _ _ Dg2 (syl _ _ _ H2 C)) as [p Hp].        (* g *)
  destruct (reflective_self_aware _ _ _ _ Hp (goedel1_eval ch)) as [q Hq].
  exact (K _ _ _ (conj Hq Hp)).
Qed.
End Any_checker.

(** ** The checker [chk] is an instance. *)
Theorem chk_reflective : reflective chk. Proof. exact rule_ex. Qed.
Theorem chk_consistency : holds (consistency chk) /\ forall p, ~ chk @ p ==> consistency chk.
Proof.
  split; [|exact (goedel2 chk chk_reflective (sound_consistent chk chk_sound))].
  change (holds (Pr chk bot) -> holds bot). intros H.
  apply (Hit_sem chk (Sm bot) bot (eval_val bot)) in H as [p Hp]. exact (chk_sound p _ Hp).
Qed.
