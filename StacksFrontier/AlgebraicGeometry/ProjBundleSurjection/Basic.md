# Covering a relative Proj by its affine-base charts

Module `StacksFrontier.AlgebraicGeometry.ProjBundleSurjection.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For relative Proj data `P` on a sheaf graded algebra over `S`, `iSup_opensRange_chart_eq_top` asserts that the open images of the charts over all affine opens of `S` cover `P.scheme`. Each chart image is the inverse image of its affine base open, and these base opens cover `S`. The result concerns the ranges of the chart morphisms and requires no homomorphism of graded algebras. The module docstring announces the morphism `Proj_S(B) → Proj_S(A)` induced by a surjection of graded algebras and its being a closed immersion, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjBundleSurjection/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 1 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProjBundleSurjection.chart_comp_map`, `Stacks.AlgebraicGeometry.ProjBundleSurjection.chart_comp_map_assoc`, `Stacks.AlgebraicGeometry.ProjBundleSurjection.chart_comp_map_comp_toBase`, `Stacks.AlgebraicGeometry.ProjBundleSurjection.isClosedImmersion_map`, `Stacks.AlgebraicGeometry.ProjBundleSurjection.isPullback_chart`, `Stacks.AlgebraicGeometry.ProjBundleSurjection.map`, `Stacks.AlgebraicGeometry.ProjBundleSurjection.map_comp_toBase`, `Stacks.AlgebraicGeometry.ProjBundleSurjection.map_comp_toBase_assoc`, `Stacks.AlgebraicGeometry.ProjBundleSurjection.projInclusionMap_comp_chartMap_comp_chart`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
