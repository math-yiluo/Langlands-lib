# Restriction of the relative Proj morphism to a base chart

Module `StacksFrontier.AlgebraicGeometry.RelativeProjInvertibleMorphism.ClauseThreeMorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : T → S`, A be a sheaf of graded algebras on S, P a `GradedPowerMap A f`, and rp relative Proj data for A. For an affine open `V ⊆ S`, write U for the covering open of P and `U_V` for the covering open of its induced affine datum on `f⁻¹(V)`. In `Stacks.AlgebraicGeometry.RelativeProjInvertibleMorphism.GradedPowerMap`, `affineDatumInclusion` identifies `U_V` with the part of U above V via the piece isomorphism and includes it into U. `affineDatumInclusion_ι` gives its composite to T as the inclusion through `f⁻¹(V)`.

`affineDatumInclusion_globalMorphism` says that restricting the global morphism along this inclusion equals the affine glued morphism `U_V → Proj (A(V))` followed by the chart of the relative Proj. The proof substitutes the formula for the piece leg of the global morphism and cancels the piece isomorphism against its inverse. The module docstring also announces the identification of `U_V` with the intersection of U and `f⁻¹(V)`, the restriction statement for every morphism `U_V → U` over T, and the uniqueness of the global morphism given clause (3); these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjInvertibleMorphism/ClauseThreeMorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 3 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeProjInvertibleMorphism.GradedPowerMap.comp_globalMorphism_eq`, `Stacks.AlgebraicGeometry.RelativeProjInvertibleMorphism.GradedPowerMap.eq_affineDatumInclusion`, `Stacks.AlgebraicGeometry.RelativeProjInvertibleMorphism.GradedPowerMap.eq_globalMorphism_of_clauseThree`, `Stacks.AlgebraicGeometry.RelativeProjInvertibleMorphism.GradedPowerMap.image_coveringOpen_affineDatum_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
