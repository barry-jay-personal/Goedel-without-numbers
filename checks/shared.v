(** The formula built with Z: one more binder, one copy of the checker fewer. *)
From Stdlib Require Import String Lia.
From Goedel Require Import core halting formulas goedel1 checker.
Open Scope string_scope.
Definition genz (ch : Combination) : Combination := Eval cbv in to_tree (star "self" (star "x"
  (fk (Val 'K) (fk (fk (Val (Sm 'K)) (fk (Val ch) (fk (sm (Ref "self")) (sm (Ref "x"))))) (Val bot))))).
Definition goedel1z (ch : Combination) : Combination := Z (genz ch).
Definition Gz (ch : Combination) : Combination := fImp (fHit ch (goedel1z ch @ Lf)) bot.
Theorem goedel1z_eval : forall ch, goedel1z ch @ Lf ==> Gz ch.
Proof. intros. apply Z_unfold. unfold genz, Gz, fImp, fHit, fEq, bot, tt, ff. run. Qed.
Fixpoint size (t : Combination) : nat := match t with Lf => 1 | Sm a => S (size a) | Fk a b => S (size a + size b) end.
Lemma size_Gz : forall c, size (Gz c) = 203 + (size c + size c). Proof. intro c. cbn. lia. Qed.
Goal size chk = 2322. Proof. vm_compute. reflexivity. Qed.
Goal size (G chk) = 7099. Proof. vm_compute. reflexivity. Qed.
Goal size (Gz chk) = 4847. Proof. vm_compute. reflexivity. Qed.
