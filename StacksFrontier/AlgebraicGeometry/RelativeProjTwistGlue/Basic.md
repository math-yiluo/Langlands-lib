# Charts and transitions of relative Proj

Module `StacksFrontier.AlgebraicGeometry.RelativeProjTwistGlue.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For assembled relative Proj data `P → S`, the chart over an affine `U ⊆ S` is an open immersion (`Stacks.AlgebraicGeometry.RelativeProjTwistGlue.isOpenImmersion_chart`), with image the preimage of U (`chart_image_top`). This follows from its defining Cartesian square. Those preimages cover P (`iSup_toBase_preimage_eq_top`) because affine opens cover S.

For affine opens `U ⊆ V ⊆ W`, the transition `U → V → W` on the charts of a sheaf graded algebra A equals the transition for `U ⊆ W` (`projInclusionMap_comp`). Both composites agree after the chart map over W, which is monic.

The module docstring also announces that the transitions are the identity on a single open, and a chart datum for the twists built from chart identifications; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProjTwistGlue/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 4 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeProjTwistGlue.chartData`, `Stacks.AlgebraicGeometry.RelativeProjTwistGlue.projInclusionMap_self`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
