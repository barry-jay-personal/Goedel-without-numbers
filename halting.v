(** * halting: the liar, which has no value, and the halting problem in the shape of Goedel I. *)
From Goedel Require Import core.

(** [not] has no fixpoint: it changes the shape of every tree. *)
Definition not : Combination := 'triage[ff, 'K1 ff, 'K1 ('K1 tt)].
Lemma not_no_fixpoint : forall v, ~ not @ v ==> v.
Proof. intros [|v|v1 v2] H; unfold not, tt, ff in H; invert_eval; discriminate. Qed.

(** deny = \x. not @ (x @ x), which is not o self_apply.  The liar is deny applied to itself: a value of it would be a fixpoint of [not]. *)
Definition deny : Combination := 'S2['K1 not, self_apply].
Definition liar : Combination := deny @ deny.
Theorem liar_no_value : forall v, ~ liar ==> v.
Proof.
  intros v H. pose proof H as H0. unfold liar in H. unfold deny at 1 in H. unfold self_apply in H. invert_eval.
  match goal with H1 : deny @ deny ==> ?a, H2 : not @ ?a ==> ?b |- _ =>
    rewrite (eval_deterministic _ _ H1 _ H0) in H2; exact (not_no_fixpoint _ H2) end.
Qed.

(** d[h] @ x = h @ x @ x @ deny @ K @ deny: it becomes the liar when h says "halts", and stops when h says
    "does not halt". *)
Definition d (h : Combination) : Combination := 'S2['S2['S2['S2[h, 'I], 'K1 deny], 'K1 'K], 'K1 deny].
Lemma d_inv : forall h x v, d h @ x ==> v -> exists b, h @ x @r x ==> b /\ b @ deny @r 'K @r deny ==> v.
Proof.
  intros h x v H. unfold d in H. generalize dependent deny. intros r H. invert_eval. eexists. split; run.
Qed.

Theorem halting : forall h,
  (forall p x, h @ p @r x ==> tt -> exists v, p @ x ==> v) ->
  (forall p x, h @ p @r x ==> ff -> forall v, ~ p @ x ==> v) ->
  ~ h @ d h @r d h ==> tt /\ ~ h @ d h @r d h ==> ff.
Proof.
  intros h Ht Hf. split; intros H.
  - destruct (Ht _ _ H) as [v Hv]. destruct (d_inv _ _ _ Hv) as [b [Hb Hr]].
    rewrite (eval_deterministic _ _ Hb _ H) in Hr. unfold tt in Hr. invert_eval.
    exact (liar_no_value _ ltac:(eassumption)).
  - apply (Hf _ _ H ('K1 deny)). destruct (eval_pair_inv _ _ _ H) as [w [x' [Hw [Hx Hb]]]]. inv_out Hx.
    unfold d, ff in *. run.
Qed.

Corollary halting_undecidable : forall h, ~ forall p x,
  (h @ p @r x ==> tt <-> exists v, p @ x ==> v) /\ (h @ p @r x ==> ff <-> ~ exists v, p @ x ==> v).
Proof.
  intros h H. destruct (halting h) as [N1 N2].
  - intros p x Hp. apply (proj1 (H p x)), Hp.
  - intros p x Hp v Hv. apply (proj2 (H p x)) in Hp. exact (Hp (ex_intro _ v Hv)).
  - apply N2, (proj2 (H _ _)). intros E. apply N1, (proj1 (H _ _)), E.
Qed.
