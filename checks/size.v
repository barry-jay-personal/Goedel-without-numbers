(** The sizes of the programs, in nodes, plus those of any parameters. *)
From Stdlib Require Import Lia.
From Goedel Require Import core halting formulas goedel1.
Fixpoint size (t : Combination) : nat := match t with Lf => 1 | Sm a => S (size a) | Fk a b => S (size a + size b) end.
Lemma s1 : forall c, size (goedel1 c) = 53 + size c. Proof. intro c. cbn. lia. Qed.
Lemma s2 : forall c, size (G c) = 133 + (size c + size c + size c). Proof. intro c. cbn. lia. Qed.
Lemma s3 : forall h, size (d h) = 110 + size h. Proof. intro h. cbn. lia. Qed.
Lemma s4 : size deny = 44. Proof. reflexivity. Qed.
