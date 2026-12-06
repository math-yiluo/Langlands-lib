# Finite domination over the base

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.SeparableGoUpDomination`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a Nagata domain and `B` a finite faithful `A`-algebra which is a normal local domain of dimension at most two. `AlgebraicGeometry.SeparableGoUp.isDominatedByFiniteOverBase` shows `IsDominatedByFiniteOverBase A B`: every normal modification `Y` of `Spec B` is dominated by a normal modification `Y'` of `Spec B` that is finite and surjective over a normal modification `X'` of `Spec A`, compatibly with `Spec B ⟶ Spec A`.

`Y ⟶ Spec B` contracts finitely many curves, whose local rings are discrete valuation rings; at each, `exists_ratio_not_isIntegralElem_residue` gives `c, c₀ ∈ A` with `c / c₀` regular and of residue not integral over the residue field of `B`. `X'` is the normalized blowup of `Spec A` in the product of the ideals `(c₀, c)`, on which that product becomes locally principal (`exists_isModification_map_eq_span_singleton`); `Y'` is the normalization of `X'` in the fraction field of `B`, a modification finite over `X'` by the `CompleteCaseStep` results for Nagata rings. On `X'` each `c / c₀` or `c₀ / c` is regular, so no point of `Y'` over a contracted curve has residue field integral over that of `B` (`false_of_isIntegral_of_span_pair_mul_eq_span_singleton`); a lifting criterion then makes `Y'` dominate `Y`. No separability of the extension of fraction fields is used.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/SeparableGoUpDomination.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
