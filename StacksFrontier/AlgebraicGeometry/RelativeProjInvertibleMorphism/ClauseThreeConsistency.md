# Compatibility of induced relative Proj data on nested opens

Module `StacksFrontier.AlgebraicGeometry.RelativeProjInvertibleMorphism.ClauseThreeConsistency`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let P be graded power-map data on `f : T → S`. For `Z ⊆ V` and a degree-n element of `A(V)`, `affineDatum_hchi` identifies evaluation in the Z-datum after restricting the element with pullback of its evaluation in the V-datum, through the iterated restriction isomorphism on module powers. The proof uses restriction of homogeneous components, restriction of the power-map values and compatibility of pulling back sections of powers.

`image_coveringOpen_affineDatum` identifies the image in T of the induced covering open with the covering open over the base open. If `Z, V` are affine, `coveringOpen_comap_affineDatum` proves that using only the sections restricted from V gives the entire covering open over Z. This follows by expressing the former as the inverse image of the covering open over V and using the nested-open formula. For a chosen `RelativeProjData`, the same affine `Z ⊆ V`, and the inclusion of the Z-covering open in that inverse image, `relativeChart_affineDatum_resLE` identifies the Z-chart map to relative Proj with the restriction of the V-chart map, by the comparison of the induced data and equality of the two source opens.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjInvertibleMorphism/ClauseThreeConsistency.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
