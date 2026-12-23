# Gödel's Theorems Without His Numbers

This is the Rocq development that accompanies the draft paper
*Gödel's Theorems Without His Numbers* by Barry Jay (23 December 2026),
included here as
[`paper/goedels-theorems-without-his-numbers.pdf`](paper/goedels-theorems-without-his-numbers.pdf).

The liar paradox, the undecidability of halting and Gödel's two
incompleteness theorems rest on a single pattern of self-application with a
twist, namely negation. Gödel grounded the self-reference by encoding formulas
and proofs as numbers. In tree calculus, programs, formulas and proofs can all
be identified with their syntax trees, so that a program can be applied to
itself as it stands. Then variants of the theorems are proved by reasoning
about small programs.

## Theorems

| Paper | Rocq name | File |
|---|---|---|
| 2.2 | `eval_deterministic` | `core.v` |
| 3.1 | `liar_no_value` | `halting.v` |
| 4.1 | `halting` | `halting.v` |
| 5.3 | `liar_not_holds` | `formulas.v` |
| 6.3 | `G_sem` | `goedel1.v` |
| 6.4 | `not_consistent_and_complete` | `goedel1.v` |
| 6.5 | `goedel1_neither` | `goedel1.v` |
| 6.6 | `goedel1_sound` | `goedel1.v` |
| 6.7 | `tarski` | `goedel1.v` |
| 7.2 | `goedel2` | `goedel2.v` |
| 7.4 | `chk_sound` | `goedel2.v` |

The theorems are about the evaluation of trees, and of formulas about trees, so
they are variants of the classical theorems, not replacements for them.

## Building

The development builds with [Rocq](https://rocq-prover.org) 9.3 and its
standard library, and has no other dependencies.

```sh
./build.sh
```

This generates a `Makefile` from `_CoqProject` and runs `make`. The build takes
under a minute. The logical library name is `Goedel`.

There are no `Admitted` proofs and no axioms. `Assumptions.v`, the last file
built, runs `Print Assumptions` on every Theorem of the paper, and on the other
results that it names. Each reports "Closed under the global context".

## Files

| File | Contents |
|---|---|
| `core.v` | trees, evaluation, bracket abstraction, and the fixfunction operator `Z` |
| `halting.v` | the liar, and the halting problem |
| `formulas.v` | formulas as trees, and when they hold |
| `goedel1.v` | the first incompleteness theorem, and Tarski's theorem |
| `checker.v` | the checker `chk` and its rules |
| `goedel2.v` | the soundness of `chk`, and the second incompleteness theorem |
| `checks/unfold.v` | the programs written with λ and without it |
| `checks/size.v`, `checks/shared.v` | the numbers of nodes given in the paper |
| `Assumptions.v` | the check that there are no axioms |

## Notation

| Paper | Rocq |
|---|---|
| `e ⟹ v` | `e ==> v` |
| `selfapply` | `self_apply` |
| `f ∘ g` | `comp f g` |
| `d[h]`, `G[checker]` | `d h`, `G ch` |
| `e₁ ≐ e₂`, `A → B`, `f hits e` | `fEq e1 e2`, `fImp A B`, `fHit f e` |
| `⊥`, `¬A` | `bot`, `fImp A bot` |
| `Pr[A]` | `Pr ch A` |

## Related

Tree calculus is introduced in
[*Reflective Programs in Tree Calculus*](https://github.com/barry-jay-personal/tree-calculus).
This paper is an offshoot of
[*Typing Rules Become Programs in Tree Calculus*](https://github.com/barry-jay-personal/typing-rules-as-programs).

## Licence

MIT. See [`LICENSE`](LICENSE).
