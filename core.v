(** * core: trees, evaluation, determinism, abstraction, and fixfunctions.
    Adapted from tree.v of github.com/barry-jay-personal/typing-rules-as-programs. *)
From Stdlib Require Import String List Bool Arith Lia.
Import ListNotations.
Open Scope string_scope.

Ltac inv_out H := inversion H; clear H; subst.

(** ** Trees *)
Inductive Combination : Set :=
| Lf : Combination
| Sm : Combination -> Combination
| Fk : Combination -> Combination -> Combination.

Notation "'K" := (Sm Lf).
Notation "'K1 x" := (Fk Lf x) (at level 60).
Notation "'S2 [ u , v ]" := (Fk (Sm u) v) (at level 0).
Notation "'I" := (Fk (Sm (Sm Lf)) (Sm Lf)).
Notation "'KI" := ('K1 'I) (at level 0).
Notation "'triage [ f0 , f1 , f2 ]" := (Fk (Fk f0 f1) f2) (at level 0).

Fixpoint eqc (a b : Combination) : bool :=
  match a, b with
  | Lf, Lf => true
  | Sm a1, Sm b1 => eqc a1 b1
  | Fk a1 a2, Fk b1 b2 => eqc a1 b1 && eqc a2 b2
  | _, _ => false
  end.
Lemma eqc_iff : forall a b, eqc a b = true <-> a = b.
Proof.
  induction a as [|a IH|a1 IH1 a2 IH2]; intros [|b|b1 b2]; cbn; try (split; congruence).
  - rewrite IH. split; congruence.
  - rewrite andb_true_iff, IH1, IH2. split; [intros [-> ->]; reflexivity|intros E; injection E; auto].
Qed.
Lemma eqc_refl : forall a, eqc a a = true. Proof. intros. apply eqc_iff. reflexivity. Qed.

(** ** Evaluation.  An expression is a tree read differently: [Sm v] marks the value [v],
    [Fk e1 e2] applies [e1] to [e2]; evaluation is eager in both positions. *)
Inductive eval : Combination -> Combination -> Prop :=
| eval_val : forall v, eval (Sm v) v
| eval_appl : forall e11 e12 e2 v1 v,
    eval (Fk e11 e12) v1 -> eval (Fk (Sm v1) e2) v -> eval (Fk (Fk e11 e12) e2) v
| eval_appr : forall v1 e21 e22 v2 v,
    eval (Fk e21 e22) v2 -> eval (Fk (Sm v1) (Sm v2)) v -> eval (Fk (Sm v1) (Fk e21 e22)) v
| eval_to_stem : forall v2, eval (Fk (Sm Lf) (Sm v2)) (Sm v2)
| eval_to_fork : forall v1 v2, eval (Fk (Sm (Sm v1)) (Sm v2)) (Fk v1 v2)
| eval_k : forall v1 v2, eval (Fk (Sm (Fk Lf v1)) (Sm v2)) v1
| eval_s : forall g f v2 v,
    eval (Fk (Fk (Sm g) (Sm v2)) (Fk (Sm f) (Sm v2))) v -> eval (Fk (Sm (Fk (Sm g) f)) (Sm v2)) v
| eval_leaf : forall f0 f1 f2, eval (Fk (Sm ('triage [f0, f1, f2])) (Sm Lf)) f0
| eval_stem : forall f0 f1 f2 v2 v,
    eval (Fk (Sm f1) (Sm v2)) v -> eval (Fk (Sm ('triage [f0, f1, f2])) (Sm (Sm v2))) v
| eval_fork : forall f0 f1 f2 v21 v22 v,
    eval (Fk (Fk (Sm f2) (Sm v21)) (Sm v22)) v ->
    eval (Fk (Sm ('triage [f0, f1, f2])) (Sm (Fk v21 v22))) v.

Notation "f @ u" := (Fk (Sm f) (Sm u)) (at level 45, left associativity).
Notation "f @r u" := (Fk f (Sm u)) (at level 45, left associativity).
Notation "e ==> v" := (eval e v) (at level 50).

Theorem eval_deterministic : forall e v, e ==> v -> forall v', e ==> v' -> v = v'.
Proof.
  intros e v Hev; induction Hev; intros v' Hev'; inv_out Hev';
    repeat match goal with
      | IH : forall w, ?e ==> w -> _ = w, H : ?e ==> _ |- _ => apply IH in H; inv_out H
      end; auto.
Qed.

Lemma eval_pair_inv : forall e1 e2 v, Fk e1 e2 ==> v ->
  exists v1 v2, e1 ==> v1 /\ e2 ==> v2 /\ v1 @ v2 ==> v.
Proof.
  intros e1 e2 v H. inversion H; subst; try (do 2 eexists; repeat split; eauto using eval; fail).
  - inversion H4; subst; do 2 eexists; repeat split; eauto using eval.
Qed.

(** [evaluate2] builds evaluation derivations by syntax; it leaves what it cannot do. *)
Ltac evaluate_expr_core recurse head :=
  match goal with
  | |- eval (Sm _) _ => eapply eval_val
  | |- eval (Fk (Fk _ _) _) _ => eapply eval_appl; [ recurse | recurse ]
  | |- eval (Fk (Sm _) (Fk _ _)) _ => eapply eval_appr; [ recurse | head ]
  | |- eval (Fk (Sm _) (Sm _)) _ => head
  end
with evaluate_head_core recurse :=
  match goal with
  | |- eval (Fk (Sm Lf) (Sm _)) _ => eapply eval_to_stem
  | |- eval (Fk (Sm (Sm _)) (Sm _)) _ => eapply eval_to_fork
  | |- eval (Fk (Sm (Fk Lf _)) (Sm _)) _ => eapply eval_k
  | |- eval (Fk (Sm (Fk (Sm _) _)) (Sm _)) _ => eapply eval_s; recurse
  | |- eval (Fk (Sm (Fk (Fk _ _) _)) (Sm Lf)) _ => eapply eval_leaf
  | |- eval (Fk (Sm (Fk (Fk _ _) _)) (Sm (Sm _))) _ => eapply eval_stem; recurse
  | |- eval (Fk (Sm (Fk (Fk _ _) _)) (Sm (Fk _ _))) _ => eapply eval_fork; recurse
  end.
Ltac evaluate_expr2 := first [ evaluate_expr_core evaluate_expr2 evaluate_head2 | idtac ]
with evaluate_head2 := first [ evaluate_head_core evaluate_expr2 | idtac ].
Ltac evaluate2 := evaluate_expr2.
Ltac run := evaluate2; repeat first [eassumption | progress evaluate2].

(** Inversion: repeatedly invert evaluations whose shape determines the rule. *)
Ltac invert_eval :=
  repeat match goal with
  | H : eval (Sm _) _ |- _ => inv_out H
  | H : eval (Fk (Fk _ _) _) _ |- _ => inv_out H
  | H : eval (Fk (Sm _) (Fk _ _)) _ |- _ => inv_out H
  | H : eval (Fk (Sm Lf) (Sm _)) _ |- _ => inv_out H
  | H : eval (Fk (Sm (Sm _)) (Sm _)) _ |- _ => inv_out H
  | H : eval (Fk (Sm (Fk Lf _)) (Sm _)) _ |- _ => inv_out H
  | H : eval (Fk (Sm (Fk (Sm _) _)) (Sm _)) _ |- _ => inv_out H
  | H : eval (Fk (Sm (Fk (Fk _ _) _)) (Sm Lf)) _ |- _ => inv_out H
  | H : eval (Fk (Sm (Fk (Fk _ _) _)) (Sm (Sm _))) _ |- _ => inv_out H
  | H : eval (Fk (Sm (Fk (Fk _ _) _)) (Sm (Fk _ _))) _ |- _ => inv_out H
  end.

(** ** Booleans, composition *)
Definition tt : Combination := 'K.
Definition ff : Combination := 'KI.
Definition bt (b : bool) : Combination := if b then tt else ff.
Definition comp (f g : Combination) : Combination := 'S2['K1 f, g].   (* f o g *)

(** ** Terms and abstraction *)
Inductive Term : Set := Ref : string -> Term | Val : Combination -> Term | App : Term -> Term -> Term.
Notation "x @@ y" := (App x y) (at level 65, left associativity).
Notation "''K1 x" := (Val 'K @@ x) (at level 60).
Notation "''S2 [ u , v ]" := (Val Lf @@ (Val Lf @@ u) @@ v) (at level 0).
Notation "''I" := (Val Lf @@ (Val Lf @@ Val 'K) @@ Val 'K) (at level 0).
Notation "''triage [ f0 , f1 , f2 ]" := (Val Lf @@ (Val Lf @@ f0 @@ f1) @@ f2) (at level 0).

(** [to_tree] reads a term without references back as a tree (junk [Lf] otherwise). *)
Fixpoint to_tree t :=
  match t with
  | Val c => c
  | t1 @@ t2 => match to_tree t1 with Lf => Sm (to_tree t2) | Sm c1 => Fk c1 (to_tree t2) | _ => Lf end
  | _ => Lf
  end.

Fixpoint star x M :=
  match M with
  | Ref y => if String.eqb x y then ''I else ''K1 (Ref y)
  | Val c => ''K1 (Val c)
  | App t1 t2 =>
      match star x t1 with
      | ''K1 t3 => match star x t2 with ''K1 t4 => ''K1 (App t3 t4) | ''I => t3 | t4 => ''S2 [''K1 t3, t4] end
      | N1 => ''S2 [N1, star x t2]
      end
  end.

Definition fk (a b : Term) : Term := Val Lf @@ a @@ b.
Definition sm (a : Term) : Term := Val Lf @@ a.
Definition none : Term := Val Lf.

(** A case analysis on the shape of [s] whose branches run only when chosen. *)
Fixpoint fv (t : Term) : list string := match t with Ref y => [y] | Val _ => [] | App a b => fv a ++ fv b end.
Fixpoint uniq (l : list string) : list string :=
  match l with [] => [] | x :: l => let r := uniq l in if existsb (String.eqb x) r then r else x :: r end.
Definition rmv (x : string) (l : list string) : list string := filter (fun y => negb (String.eqb x y)) l.
Definition stars (vs : list string) (t : Term) : Term := fold_right star t vs.
Definition refs (h : Term) (vs : list string) : Term := fold_left (fun acc v => acc @@ Ref v) vs h.
Definition case3 (s : Term) (L : Term) (x : string) (S : Term) (y z : string) (F : Term) : Term :=
  let vs := uniq (fv L ++ rmv x (fv S) ++ rmv y (rmv z (fv F))) in
  refs (''triage[stars vs L, star x (stars vs S), star y (star z (stars vs F))] @@ s) vs.

(** ** Fixfunctions.  [Z f @ x] unfolds to [f @ Z f @ x]; waiting keeps every stage a value. *)
Notation "'wait [ M , N ]" := ('S2 [ 'S2 [ 'K1 M, 'K1 N], 'I]) (at level 0).
Definition self_apply := 'S2['I,'I].
Definition bz : Combination := Eval cbv in to_tree (star "w" (''S2 [ ''S2 [ ''K1 (Val self_apply), ''K1 (Ref "w")], ''I])).
Definition Z f := 'wait [ self_apply, 'S2['K1 f, bz]].

Lemma Z_unfold : forall f x v, f @ (Z f) @r x ==> v -> Z f @ x ==> v.
Proof.
  intros f x v Hv. destruct (eval_pair_inv _ _ _ Hv) as [a [c [Ha [Hc Hw]]]]; inv_out Hc.
  unfold Z, self_apply, bz. run.
Qed.
Lemma Z_unfold_inv : forall f x v, Z f @ x ==> v -> f @ (Z f) @r x ==> v.
Proof.
  intros f x v Hv. unfold Z, self_apply, bz in Hv. invert_eval.
  eapply eval_appl; eassumption.
Qed.
