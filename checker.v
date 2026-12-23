(** * checker: a checker with eight kinds of certificate, that refers to itself. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
From Goedel Require Import core halting formulas goedel1.
Open Scope string_scope.

(** ** Equality of trees, as a program on pairs *)
Definition eq_body : Combination := Eval cbv in to_tree (star "self" (star "c"
  (case3 (Ref "c") none "_" none "x" "y"
    (case3 (Ref "x")
       (case3 (Ref "y") (Val tt) "_" (Val ff) "_" "_" (Val ff))
       "a" (case3 (Ref "y") (Val ff) "b" (Ref "self" @@ fk (Ref "a") (Ref "b")) "_" "_" (Val ff))
       "a1" "a2" (case3 (Ref "y") (Val ff) "_" (Val ff) "b1" "b2"
         (Ref "self" @@ fk (Ref "a1") (Ref "b1") @@ (Ref "self" @@ fk (Ref "a2") (Ref "b2")) @@ Val ff)))))).
Definition equal : Combination := Z eq_body.
Lemma equal_at : forall a b, equal @ Fk a b ==> bt (eqc a b).
Proof.
  induction a as [|a IH|a1 IH1 a2 IH2]; intros [|b|b1 b2]; apply Z_unfold; fold equal;
    generalize dependent equal; intros self; intros; unfold eq_body; cbn [eqc].
  1-8: try specialize (IH b); run.
  specialize (IH1 b1); specialize (IH2 b2).
  destruct (eqc a1 b1); cbn [bt andb] in *; unfold tt, ff in *; run.
Qed.

(** ** The checker.  [Pr s A] says that [s] returns [A]. *)
Definition Pr (s A : Combination) : Combination := fHit s (Sm A).

Definition imp (A B : Term) : Term := fk (Val 'K) (fk A B).
Definition hit (e : Term) : Term := fk (Val (Sm 'K)) (fk (Ref "self") e).
Definition pr (A : Term) : Term := hit (sm A).
Definition skip : Term := Val top.   (* the value when no rule applies *)
Definition two (d x y : string) (M : Term) : Term := case3 (Ref d) skip "_" skip x y M.
Fixpoint select (rs : list Term) : Term :=
  match rs with [] => skip | r :: rs => case3 (Ref "n") r "n" (select rs) "_" "_" skip end.
Definition mentions : Term := fk (sm (Ref "a")) (sm (Ref "b")).

Definition chk_body (eq : Combination) : Combination := Eval cbv in to_tree (star "self" (star "c"
  (two "c" "n" "d" (select [
    (* K    (a,b)     *) two "d" "a" "b" (imp (Ref "a") (imp (Ref "b") (Ref "a")));
    (* S    (a,(b,c)) *) two "d" "a" "e" (two "e" "b" "c"
        (imp (imp (Ref "a") (imp (Ref "b") (Ref "c")))
             (imp (imp (Ref "a") (Ref "b")) (imp (Ref "a") (Ref "c")))));
    (* MP   (p,(q,b)) *) two "d" "p" "e" (two "e" "q" "b"
        (Val eq @@ fk (Ref "self" @@ Ref "p") (imp (Ref "self" @@ Ref "q") (Ref "b")) @@ Ref "b" @@ skip));
    (* D1   p         *) pr (Ref "self" @@ Ref "d");
    (* D2   (a,b)     *) two "d" "a" "b" (imp (pr (imp (Ref "a") (Ref "b"))) (imp (pr (Ref "a")) (pr (Ref "b"))));
    (* D3   a         *) imp (pr (Ref "d")) (pr (pr (Ref "d")));
    (* run  (f,u)     *) two "d" "a" "b" (imp (hit mentions) (pr (Ref "a" @@ Ref "b")));
    (* run' (f,u)     *) two "d" "a" "b" (imp (pr (Ref "a" @@ Ref "b")) (hit mentions)) ])))).
Definition chk : Combination := Z (chk_body equal).

Fixpoint num (n : nat) : Combination := match n with O => Lf | S n => Sm (num n) end.
Definition cert (n : nat) (d : Combination) : Combination := Fk (num n) d.

(** The rules, read as a relation between certificates and values, given the program [s] itself. *)
Inductive rule (s : Combination) : Combination -> Combination -> Prop :=
| r_none : forall c, rule s c top
| r_K : forall a b, rule s (cert 0 (Fk a b)) (fImp a (fImp b a))
| r_S : forall a b c, rule s (cert 1 (Fk a (Fk b c)))
    (fImp (fImp a (fImp b c)) (fImp (fImp a b) (fImp a c)))
| r_MP : forall p q a b, s @ p ==> fImp a b -> s @ q ==> a -> rule s (cert 2 (Fk p (Fk q b))) b
| r_D1 : forall p a, s @ p ==> a -> rule s (cert 3 p) (Pr s a)
| r_D2 : forall a b, rule s (cert 4 (Fk a b)) (fImp (Pr s (fImp a b)) (fImp (Pr s a) (Pr s b)))
| r_D3 : forall a, rule s (cert 5 a) (fImp (Pr s a) (Pr s (Pr s a)))
| r_run : forall f u w, f @ u ==> w -> rule s (cert 6 (Fk f u)) (fImp (fHit s (f @ u)) (Pr s w))
| r_run' : forall f u w, f @ u ==> w -> rule s (cert 7 (Fk f u)) (fImp (Pr s w) (fHit s (f @ u))).

Ltac shapes := unfold cert, num, fImp, Pr, fHit, fEq in *.
Lemma body_inv : forall s c w, chk_body equal @ s @r c ==> w -> rule s c w.
Proof.
  intros s c w H. pose proof equal_at as Q. revert Q H. generalize equal. intros eq Q H.
  unfold chk_body in H.
  destruct c as [|c|n d]; [invert_eval; constructor|invert_eval; constructor|].
  Ltac by_rule r := invert_eval; first [apply r_none | eapply r; eassumption].
  destruct n as [|[|[|[|[|[|[|[|n|]|]|]|]|]|]|]|].
  9-17: invert_eval; apply r_none.
  8: destruct d; by_rule r_run'.
  7: destruct d; by_rule r_run.
  6: by_rule r_D3.
  5: destruct d; by_rule r_D2.
  4: by_rule r_D1.
  2: destruct d as [| |x [| |]]; by_rule r_S.
  1: destruct d; by_rule r_K.
  destruct d as [| |p [| |q b]]; try (invert_eval; apply r_none; fail).
  invert_eval.
  match goal with H1 : ?e @ Fk ?a ?b ==> ?r, H2 : forall _ _, ?e @ _ ==> _ |- _ =>
    pose proof (eval_deterministic _ _ H1 _ (H2 a b)); subst r; clear H1 end.
  match goal with H1 : context [eqc ?a ?b] |- _ => destruct (eqc a b) eqn:E end;
    cbn [bt] in *; unfold tt, ff in *; invert_eval; [|apply r_none].
  apply eqc_iff in E. subst. eapply r_MP; eassumption.
Qed.
Lemma chk_inv : forall c w, chk @ c ==> w -> rule chk c w.
Proof. intros c w H. apply body_inv, Z_unfold_inv, H. Qed.

Lemma chk_rule : forall c w, rule chk c w -> w <> top -> chk @ c ==> w.
Proof.
  intros c w H N. apply Z_unfold. fold chk. generalize dependent chk. intros s H.
  pose proof equal_at as Q. revert Q. generalize equal. intros eq Q.
  inversion H; subst; [contradiction|..]; shapes; unfold chk_body; try (run; fail).
  match goal with H1 : s @ _ ==> Fk ?x ?y |- _ => pose proof (Q (Fk x y) (Fk x y)) as E end.
  rewrite eqc_refl in E. unfold bt, tt in E. run.
Qed.

