# Complete intersection predicates for algebras and presentations

Module `StacksFrontier.RingTheory.CompleteIntersection.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a field `k`, `IsGlobalCompleteIntersection` means the zero algebra or a polynomial quotient in `n` variables by `c ≤ n` equations with dimension `n − c` (natural subtraction). `IsLocalCompleteIntersection` asks for a set generating the unit ideal whose principal localizations are global complete intersections. `IsCompleteIntersection` asks for a regular local `k`-algebra `R` essentially of finite type and a regular list in `R` such that the quotient of `R` by the list is `k`-isomorphic to `S`. The ring `R` is in the universe of `k`; the list can be empty. No finite-type or locality hypothesis on `S` is imposed. The docstrings cite a lemma identifying the condition `Ideal.span s = ⊤` with a covering of `Spec S` by the `D(g)`; that lemma is not in the file.

For a commutative base ring `R`, the class `Algebra.Presentation.IsRelativeGlobalCompleteIntersection` requires of a presentation with finitely many variables (`n` of them) and relations (`c` of them) that `dim (κ(p) ⊗_R S) + c = n` for each prime `p` with nonzero fibre ring (field `ringKrullDim_fiber_add_card_eq_card`). The equality is additive in `WithBot ℕ∞`; zero fibres impose no condition. The class `Algebra.StacksIsRelativeGlobalCompleteIntersection` asserts existence of such a presentation indexed by `Fin n` and `Fin c` (field `out`).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00S9](https://stacks.math.columbia.edu/tag/00S9) | `IsGlobalCompleteIntersection` | (1) |
| [00S9](https://stacks.math.columbia.edu/tag/00S9) | `IsLocalCompleteIntersection` | (2) |
| [00SD](https://stacks.math.columbia.edu/tag/00SD) | `IsCompleteIntersection` | Items (1)-(4) are the four clauses of the body, in order. The source's condition `f_1, …, f_c ∈ 𝔪_R` is not stated separately: over the local ring `R` it is equivalent, given item (3), to the nonvanishing of `R/(f_1, …, f_c)` that Mathlib's `RingTheory.Sequence.IsRegular` already carries. The source's hypotheses that `S` be local and essentially of finite type over `k` are omitted, both being consequences of the existence of `R`, as with the finite type hypothesis in Definition 00S9. The witness `R` is quantified in the universe of `k`. See the module docstring. |
| [00SP](https://stacks.math.columbia.edu/tag/00SP) | `Algebra.Presentation.IsRelativeGlobalCompleteIntersection` | The source's displayed `S = R[x_1, …, x_n]/(f_1, …, f_c)`, a presentation together with the dimension property of its fibres; `Algebra.StacksIsRelativeGlobalCompleteIntersection` is the property of the ring map, defined through this one. Stated for arbitrary finite index types, with `n = Nat.card ι` and `c = Nat.card σ`. The fibre ring is `Ideal.Fiber p S = κ(p) ⊗[R] S`, and `dim = n - c` is written additively as `ringKrullDim (p.Fiber S) + Nat.card σ = Nat.card ι` in `WithBot ℕ∞` rather than with the truncated subtraction `Algebra.Presentation.dimension`. See the module docstring. |
| [00SP](https://stacks.math.columbia.edu/tag/00SP) | `Algebra.StacksIsRelativeGlobalCompleteIntersection` | Stated for an `R`-algebra `S`, as Mathlib states `Algebra.Smooth` and as the sibling `Algebra.Syntomic` (00SL) is stated; for a ring map `f : R →+* S` it is `Algebra.StacksIsRelativeGlobalCompleteIntersection R S` at `f.toAlgebra`. The presentation `S = R[x_1, …, x_n]/(f_1, …, f_c)` is `Algebra.Presentation R S (Fin n) (Fin c)` and the dimension condition on it is `Algebra.Presentation.IsRelativeGlobalCompleteIntersection`, through which this one is defined, as Mathlib defines `Algebra.IsStandardSmoothOfRelativeDimension` through `Algebra.SubmersivePresentation`. See the module docstring. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 19.3.6 | `IsLocalCompleteIntersection` |  |
| SGA | 6 0 3.2 | `IsLocalCompleteIntersection` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/CompleteIntersection/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `Algebra.IsRelativeGlobalCompleteIntersection` is `Algebra.StacksIsRelativeGlobalCompleteIntersection` here; `Algebra.IsRelativeGlobalCompleteIntersection.mk` is `Algebra.StacksIsRelativeGlobalCompleteIntersection.mk` here; `Algebra.IsRelativeGlobalCompleteIntersection.out` is `Algebra.StacksIsRelativeGlobalCompleteIntersection.out` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
