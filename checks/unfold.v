(** The programs of the paper, with and without lambda. *)
From Stdlib Require Import String.
From Goedel Require Import core halting formulas goedel1.
Open Scope string_scope.
Notation x := (Ref "x").
Definition after (f : Combination) := Sm (Sm ('K1 f)).
Goal forall f g, after f @ g ==> comp f g.
Proof. intros; unfold after, comp; run. Qed.
Goal forall f, Z f = 'wait[self_apply, comp f ('S2[comp Lf (comp Lf (comp (after self_apply) 'K)), 'K1 'I])].
Proof. reflexivity. Qed.
(** The two forms of each program, with and without lambda, are the same tree. *)
Goal deny = to_tree (star "x" (Val not @@ (x @@ x))). Proof. reflexivity. Qed.
Goal deny = comp not self_apply. Proof. reflexivity. Qed.
Goal forall h, d h = to_tree (star "x" (Val h @@ x @@ x @@ Val deny @@ Val 'K @@ Val deny)). Proof. reflexivity. Qed.
Goal forall h, d h = 'S2['S2['S2['S2[h, 'I], 'K1 deny], 'K1 'K], 'K1 deny]. Proof. reflexivity. Qed.
Goal neg = to_tree (star "x" (fk (Val 'K) (fk x (Val bot)))). Proof. reflexivity. Qed.
Goal forall f, hit f = to_tree (star "x" (fk (Val (Sm 'K)) (fk (Val f) x))). Proof. reflexivity. Qed.
Goal dup = to_tree (star "x" (fk (sm x) (sm x))). Proof. reflexivity. Qed.
Goal forall T, says T = to_tree (star "x" (fk (Val Lf) (fk (fk (Val (Sm T)) x) (Val (Sm tt))))). Proof. reflexivity. Qed.
Goal forall c, goedel1 c = to_tree (star "x" (Val neg @@ (Val (hit c) @@ (Val dup @@ x)))). Proof. reflexivity. Qed.
Goal forall T, tliar T = to_tree (star "x" (Val neg @@ (Val (says T) @@ (Val dup @@ x)))). Proof. reflexivity. Qed.
