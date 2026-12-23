(** * Assumptions: every Theorem of the paper, in order, then the other results that it names.
    Each reports "Closed under the global context", so there are no axioms. *)
From Goedel Require Import core halting formulas goedel1 checker goedel2.

(** ** Theorems *)
Print Assumptions core.eval_deterministic.
Print Assumptions halting.liar_no_value.
Print Assumptions halting.halting.
Print Assumptions formulas.liar_not_holds.
Print Assumptions goedel1.G_sem.
Print Assumptions goedel1.not_consistent_and_complete.
Print Assumptions goedel1.goedel1_neither.
Print Assumptions goedel1.goedel1_sound.
Print Assumptions goedel1.tarski.
Print Assumptions goedel2.goedel2.
Print Assumptions goedel2.chk_sound.

(** ** Other results named in the paper *)
Print Assumptions halting.halting_undecidable.
Print Assumptions goedel1.goedel1_eval.
Print Assumptions goedel1.not_consistent_and_complete_any.
Print Assumptions goedel1.sound_consistent.
Print Assumptions goedel2.consistent_iff.
Print Assumptions goedel2.reflective_self_aware.
Print Assumptions core.Z_unfold.
Print Assumptions core.Z_unfold_inv.
Print Assumptions goedel2.chk_reflective.
Print Assumptions goedel2.chk_consistency.
