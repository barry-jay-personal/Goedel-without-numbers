(** * goedel1: Goedel's first incompleteness theorem, and Tarski's theorem. *)
From Stdlib Require Import String.
From Goedel Require Import core halting formulas.
Open Scope string_scope.

(** Programs that build formulas: neg @ A is the negation of A, hit[f] @ e is (f hits e), and dup @ x is
    the expression [x @ x], which is built but not evaluated. *)
Definition neg : Combination := comp (Sm 'K) 'S2[Lf, 'K1 bot].
Definition hit (f : Combination) : Combination := comp (Sm (Sm 'K)) (Sm f).
Definition dup : Combination := 'S2[comp Lf Lf, Lf].

(** goedel1[ch] = \x. (ch hits x @ x) -> bot.  G[ch] is the value of goedel1[ch] applied to itself. *)
Definition body (ch x : Combination) : Combination := fImp (fHit ch (x @ x)) bot.
Definition goedel1 (ch : Combination) : Combination := comp neg (comp (hit ch) dup).
Definition G (ch : Combination) : Combination := body ch (goedel1 ch).

Lemma goedel1_at : forall ch x, goedel1 ch @ x ==> body ch x.
Proof. intros. unfold goedel1, neg, hit, dup, comp, body, fImp, fHit, fEq, bot, tt, ff. run. Qed.
Theorem goedel1_eval : forall ch, goedel1 ch @ goedel1 ch ==> G ch.
Proof. intros. apply goedel1_at. Qed.

(** A checker is consistent if it never hits both a formula and its negation. *)
Definition consistent (ch : Combination) : Prop :=
  forall A u v, ~ (ch @ u ==> A /\ ch @ v ==> fImp A bot).

(** Any meaning [H] of trees as formulas will do, if [f hits e] and negation keep their meaning. *)
Section Any_formulas.
Variable H : Combination -> Prop.
Hypothesis H_hit : forall f e, H (fHit f e) <-> exists p v, f @ p ==> v /\ e ==> v.
Hypothesis H_neg : forall A, H (fImp A bot) <-> ~ H A.
Theorem G_sem_any : forall ch, H (G ch) <-> ~ exists p, ch @ p ==> G ch.
Proof.
  intros ch. unfold G at 1, body. rewrite H_neg, H_hit. split; intros N.
  - intros [p Hp]. apply N. exists p, (G ch). split; [exact Hp|apply goedel1_eval].
  - intros [p [v [Hp Hv]]]. apply N. exists p.
    rewrite (eval_deterministic _ _ (goedel1_eval ch) _ Hv). exact Hp.
Qed.
Theorem not_consistent_and_complete_any : forall ch,
  ~ (consistent ch /\ (forall f, H f -> exists p, ch @ p ==> f)).
Proof.
  intros ch [K C].
  assert (F : ~ H (G ch)) by (intros Q; exact (proj1 (G_sem_any ch) Q (C _ Q))).
  destruct (C _ (proj2 (H_neg _) F)) as [q Hq].
  apply F, G_sem_any. intros [p Hp]. exact (K _ _ _ (conj Hp Hq)).
Qed.
End Any_formulas.

(** Our formulas are an instance.  G[ch] holds exactly when ch never hits it. *)
Lemma holds_hit : forall f e, holds (fHit f e) <-> exists p v, f @ p ==> v /\ e ==> v.
Proof. reflexivity. Qed.
Lemma holds_neg : forall A, holds (fImp A bot) <-> ~ holds A.
Proof. intros. cbn [holds fImp]. split; intros N Q; [exact (bot_false (N Q))|destruct (N Q)]. Qed.
Theorem G_sem : forall ch, holds (G ch) <-> ~ exists p, ch @ p ==> G ch.
Proof. exact (G_sem_any holds holds_hit holds_neg). Qed.

(** A checker is complete if it hits every formula that holds. *)
Definition complete (ch : Combination) : Prop := forall f, holds f -> exists p, ch @ p ==> f.
Theorem not_consistent_and_complete : forall ch, ~ (consistent ch /\ complete ch).
Proof. exact (not_consistent_and_complete_any holds holds_hit holds_neg). Qed.

(** Goedel's own version, which does not mention [holds].  A self-aware checker knows what it hits;
    a reliable one does not claim, wrongly, to hit something. *)
Definition self_aware (ch : Combination) : Prop := forall p f u v,
  ch @ p ==> v -> f @ u ==> v -> exists q, ch @ q ==> fHit ch (f @ u).
Definition reliable (ch : Combination) : Prop := forall q f u v,
  ch @ q ==> fImp (fImp (fHit ch (f @ u)) bot) bot -> f @ u ==> v -> ~ ~ exists p, ch @ p ==> v.
Theorem goedel1_neither : forall ch, consistent ch -> self_aware ch -> reliable ch ->
  forall p, ~ ch @ p ==> G ch /\ ~ ch @ p ==> fImp (G ch) bot.
Proof.
  intros ch K W R.
  assert (N : forall p, ~ ch @ p ==> G ch).
  { intros p Hp. destruct (W _ _ _ _ Hp (goedel1_eval ch)) as [q Hq]. exact (K _ _ _ (conj Hq Hp)). }
  intros p. split; [apply N|]. intros Hq. apply (R _ _ _ _ Hq (goedel1_eval ch)). intros [q H]. exact (N q H).
Qed.

(** A checker is sound if its values all hold.  Then the formula that it misses is G[ch]. *)
Definition sound (ch : Combination) : Prop := forall p w, ch @ p ==> w -> holds w.
Theorem sound_consistent : forall ch, sound ch -> consistent ch.
Proof. intros ch S A u v [Hu Hv]. exact (bot_false (S _ _ Hv (S _ _ Hu))). Qed.
Theorem goedel1_sound : forall ch, sound ch ->
  holds (G ch) /\ forall p, ~ ch @ p ==> G ch /\ ~ ch @ p ==> fImp (G ch) bot.
Proof.
  intros ch S.
  assert (NP : forall p, ~ ch @ p ==> G ch).
  { intros p Hp. apply (proj1 (G_sem ch) (S _ _ Hp)). exists p. exact Hp. }
  assert (T : holds (G ch)) by (apply G_sem; intros [p Hp]; exact (NP p Hp)).
  split; [exact T|]. intros p. split; [apply NP|]. intros Hp.
  exact (bot_false (S _ _ Hp T)).
Qed.
Theorem sound_reliable : forall ch, sound ch -> reliable ch.
Proof.
  intros ch S q f u v Hq He N. apply bot_false, (S _ _ Hq). intros [p [w [H1 H2]]].
  destruct N. exists p. rewrite (eval_deterministic _ _ He _ H2). exact H1.
Qed.
Corollary not_sound_and_complete : forall ch, ~ (sound ch /\ complete ch).
Proof. intros ch [S C]. exact (not_consistent_and_complete ch (conj (sound_consistent ch S) C)). Qed.

(** Tarski: the liar for [T].  L[T] = (T @ (tliar[T] @ tliar[T]) = tt) -> bot says that [T] does not return [tt] at it. *)
Definition tbody (T x : Combination) : Combination :=
  fImp (fEq (Fk (Sm T) (x @ x)) (Sm tt)) bot.
Definition says (T : Combination) : Combination := comp 'K 'S2[comp Lf (Sm (Sm T)), 'K1 (Sm tt)].
Definition tliar (T : Combination) : Combination := comp neg (comp (says T) dup).
Definition L (T : Combination) : Combination := tbody T (tliar T).
Lemma tliar_eval : forall T, tliar T @ tliar T ==> L T.
Proof. intros. unfold L, tbody, tliar, neg, says, dup, comp, fImp, fEq, bot, tt, ff. run. Qed.
Lemma app_value : forall T e1 e2 u v, Fk e1 e2 ==> u -> (Fk (Sm T) (Fk e1 e2) ==> v <-> T @ u ==> v).
Proof.
  intros T e1 e2 u v He. split; intros H.
  - destruct (eval_pair_inv _ _ _ H) as [a [b [Ha [Hb R]]]]. inversion Ha; subst.
    rewrite (eval_deterministic _ _ He _ Hb). exact R.
  - exact (eval_appr _ _ _ _ _ He H).
Qed.
Theorem tarski : forall T, ~ forall f, T @ f ==> tt <-> holds f.
Proof.
  intros T H.
  assert (E : holds (fEq (Fk (Sm T) (tliar T @ tliar T)) (Sm tt)) <-> T @ L T ==> tt).
  { cbn [holds fEq]. split.
    - intros Q. apply (app_value _ _ _ _ _ (tliar_eval T)), Q. constructor.
    - intros Q v. rewrite (app_value _ _ _ _ _ (tliar_eval T)). split; intros W.
      + rewrite (eval_deterministic _ _ W _ Q). constructor.
      + inversion W; subst. exact Q. }
  assert (N : ~ holds (L T)).
  { intros Q. apply bot_false. apply Q, E, H, Q. }
  apply N. intros Q. exfalso. apply N, H, E, Q.
Qed.
