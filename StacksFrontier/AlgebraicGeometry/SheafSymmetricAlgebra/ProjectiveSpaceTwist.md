# Reducing the hyperplane-sheaf comparison to a chart

Module `StacksFrontier.AlgebraicGeometry.SheafSymmetricAlgebra.ProjectiveSpaceTwist`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Under the comparison of the free projective bundle with projective space over X, pulling back the projective-space twisting sheaf is the same as pulling the integral O(1) back along the map to the integral model (`pullbackProjectiveBundleIsoHomTwistingSheafIso`, from `projectiveBundleIsoProjectiveSpace_hom_comp_toIntegralAtUniverse`). Restricting further to the chart of an affine open gives the inverse image along its homogeneous-coordinate morphism (`pullbackChartTwistingSheafIso`).

`HasFreeBundleTwistOne` is the hypothesis that the inverse image of the integral O(1) along the map to the integral model is the glued degree-one twist of the bundle; under it, `nonempty_pullback_projectiveSpaceTwistingSheaf_iso_twistOne` identifies the pullback of the projective-space twisting sheaf with that twist. `HasChartTwistOne` is the hypothesis that the chartwise inverse image agrees with the degree-one twist of each affine chart. If the base is affine, the chart of the top open is an isomorphism onto the whole projective bundle. Comparing both sheaves on that chart and using that modules with isomorphic pullbacks along an isomorphism are isomorphic (`nonempty_iso_of_nonempty_pullback_iso`) yields `HasFreeBundleTwistOne` from `HasChartTwistOne` over an affine base (`hasFreeBundleTwistOne_of_hasChartTwistOne`). The pullback identity itself holds on any base.

The module docstring says that the module half of Tag 01OE and `HasFreeBundleTwistOne` are proved equivalent; only the implication from `HasFreeBundleTwistOne` is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/ProjectiveSpaceTwist.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 8 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SymGraded.freeProjectiveBundle_eq`, `Stacks.SymGraded.hasFreeBundleTwistOne_of_nonempty`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
