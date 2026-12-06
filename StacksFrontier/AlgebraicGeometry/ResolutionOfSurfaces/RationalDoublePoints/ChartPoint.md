# The coordinate ring of a standard affine blowup chart

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.ChartPoint`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For ideal sheaf data `I` on a scheme `X`, an affine open `U` and `a ∈ I(U)`, `blowupChartRing` is the subalgebra `𝒪_X(U)[I(U)/a]` of the localization `𝒪_X(U)[1/a]`. There is no non-zero-divisor hypothesis on `a`.

The module docstring announces results on stalks and residue fields at points of the chart, and on choosing the next centre of a sequence of point blowups inside it, that are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/ChartPoint.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 1 are kept. The 10 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.PointBlowupStage.exists_next_of_chart`, `AlgebraicGeometry.blowUpToBase_blowupChartι`, `AlgebraicGeometry.blowupChartι_mem_range_relativeProjChart`, `AlgebraicGeometry.germ_comp_stalkMap_blowupChartι`, `AlgebraicGeometry.germ_comp_stalkMap_comp_residue_comp_residueFieldMap_blowupChartι`, `AlgebraicGeometry.isClosed_singleton_of_isIso_residueFieldMap`, `AlgebraicGeometry.isIso_residueFieldMap_blowupChartι`, `AlgebraicGeometry.map_maximalIdeal_eq_span_germ_blowupChartι`, `AlgebraicGeometry.surjective_comp_toStalk_comp_residue`, `AlgebraicGeometry.surjective_germ_comp_stalkMap_comp_residue_blowupChartι`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
