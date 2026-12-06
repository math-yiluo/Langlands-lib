# A direct sum is Mittag-Leffler if and only if each summand is

Module `StacksFrontier.Algebra.MittagLeffler.DirectSum`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `R` be a commutative ring and `(M i)` a family of `R`-modules indexed by any type `ι`. The file proves Tag 059P: `⨁ i, M i` is Mittag-Leffler if and only if every `M i` is. Being Mittag-Leffler is written out as condition (1) of Tag 059E: every map `f : P → M` from a finitely presented module has a map `g : P → Q` into a finitely presented module with `Ker(f ⊗ id_N) = Ker(g ⊗ id_N)` for every `N`.

## Main result

- `Module.mittagLeffler_directSum_iff` (also `Stacks.MittagLeffler.DirectSumCriterion.solution`): for `R : Type u`, `ι : Type v` and `M : ι → Type v`, the condition for Mathlib's `DirectSum ι M` is equivalent to the condition for every `M i`, with `P`, `Q` and `N` ranging over `Type v`.

Private helpers prove that `Ker(f ⊗ id_N)` is the intersection of the kernels of the components `(π i ∘ f) ⊗ id_N` for a map `f` into a direct sum, that a map from a finitely generated module into a direct sum has only finitely many nonzero components, that composing with a split injection does not change tensored kernels, and that for finitely many maps into finitely presented modules the map into their direct sum has, after tensoring with any `N`, kernel the intersection of their tensored kernels.

## Proof

"Only if": the inclusion `DirectSum.lof` is split by `DirectSum.component`, so a witness for `lof i ∘ f` serves `f`. "If": a map `f` from a finitely presented `P` has nonzero components only on a finite set `s`; choosing witnesses `g i` for the components with `i ∈ s`, the map into `⨁ i ∈ s, Q i` is a witness for `f`. This is the direct argument that the source gives as an alternative; the main route of the source, through Tag 059N, Tag 059E (1) or Lemma 0AS7, is not followed.

## Watch for

- No smallness of `R` is assumed, unlike the neighbouring statements. Since every quantifier ranges over `Type v`, for `R` not `v`-small the displayed condition is the condition restricted to modules of `Type v`; the comments recover the general statement by passing to `ULift` copies in a larger universe.
- The module is the external `DirectSum`; a module with an internal decomposition has to be transported along `DirectSum.coeLinearMap`.
- The index type lives in the same universe as the summands.

## References

Tag 059P; the comments also cite Tags 059B, 059C, 059E, 059F, 059I, 059M, 059N, 059R, 05CQ and 0AS7.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [059P](https://stacks.math.columbia.edu/tag/059P) | `Module.mittagLeffler_directSum_iff` | Mittag-Leffler is spelled out inline as condition (1) of 059E, as in 059M, 059N and 05CQ; the module is `Mathlib`'s `DirectSum`, as in `Module.Flat.directSum_iff`. No smallness of `R` is assumed, neither direction using it. See the module docstring. |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/MittagLeffler/DirectSum.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
