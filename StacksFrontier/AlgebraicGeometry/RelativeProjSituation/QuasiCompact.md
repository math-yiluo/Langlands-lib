# Quasi-compactness of relative Proj and blowups

Module `StacksFrontier.AlgebraicGeometry.RelativeProjSituation.QuasiCompact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`quasiCompact_relativeProjToBase` proves quasi-compactness of the relative Proj structure morphism if the absolute charts over every affine base open are quasi-compact. The inverse image of each such open is the range of the corresponding chart and hence is quasi-compact.

For the Rees algebra of a quasi-coherent ideal sheaf `I` on `X` and an affine open `V`, `reesSectionAmbient` sends a degree-n section over `V` to its image in `I(V)ⁿ ⊆ Γ(X, V)`. It is additive, injective and multiplicative for the graded product, and every element of `I(V)ⁿ` has a chosen preimage `reesSectionLift`. `reesLiftIdeal` is the ideal of elements of `I(V)ⁿ` whose degree-n lift lies in a given ideal `T` of the section ring; by `pow_succ_le_reesLiftIdeal`, if it contains `I(V)` in degree one, it contains `I(V)ⁿ⁺¹` in degree n + 1. So when `I(V)` is finitely generated, the degree-one lifts of finitely many generators span an ideal containing every homogeneous element of positive degree, and `AlgebraicGeometry.Proj.compactSpace_iff` gives `compactSpace_proj_reesSectionRingGrading`: the Rees chart over `V` is quasi-compact.

`quasiCompact_blowUpToBase` combines the two: for a finite-type ideal sheaf `I`, the blowup is quasi-compact over `X`. The Lean file calls this the quasi-compactness half of the relative ampleness of the blowup twist (Stacks Tag 02NS); no ampleness is proved here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjSituation/QuasiCompact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
