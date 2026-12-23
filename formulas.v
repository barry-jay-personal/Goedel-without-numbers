(** * formulas: formulas as trees, their meaning, and the liar. *)
From Goedel Require Import core halting.

(** Equation of expressions, implication, and [fHit f e]: the program [f] hits the value of [e], at some argument.
    Expressions are trees, so they appear in formulas as they stand. *)
Definition fEq (e1 e2 : Combination) : Combination := Fk Lf (Fk e1 e2).
Definition fImp (A B : Combination) : Combination := Fk 'K (Fk A B).
Definition fHit (f e : Combination) : Combination := Fk (Sm 'K) (Fk f e).

(** An equation holds when both sides have the same values. A tree that is not a formula does not hold. *)
Fixpoint holds (f : Combination) : Prop :=
  match f with
  | Fk Lf (Fk e1 e2) => forall v, e1 ==> v <-> e2 ==> v
  | Fk (Sm Lf) (Fk A B) => holds A -> holds B
  | Fk (Sm (Sm Lf)) (Fk f e) => exists p v, f @ p ==> v /\ e ==> v
  | _ => False
  end.

Definition top : Combination := fEq (Sm tt) (Sm tt).
Lemma top_holds : holds top. Proof. intros v. reflexivity. Qed.
Definition bot : Combination := fEq (Sm ff) (Sm tt).
Lemma bot_false : ~ holds bot.
Proof. intros H. cbn in H. pose proof (proj1 (H ff) (eval_val _)) as E. inv_out E. Qed.

(** The liar has no value, so it is neither true nor false. *)
Theorem liar_not_holds : forall b, ~ holds (fEq liar (Sm b)).
Proof. intros b H. cbn in H. apply (liar_no_value b), (proj2 (H b)), eval_val. Qed.
