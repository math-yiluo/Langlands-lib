# Pulling back base functions to relative Proj charts

Module `StacksFrontier.AlgebraicGeometry.RelativeProj.ChartBaseSection`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For the chart over an affine open U of the base, `chartBaseSection` pulls a function on U back to the projective spectrum of the graded section ring over U. `chartBaseSection_eq` shows it is the pullback along `Proj.toSpecZero` of the degree-zero element `sectionRingBaseMap U r`, so its value at every homogeneous prime is the constant fraction with that numerator and denominator 1 (`chartBaseSection_val`; for the restriction `chartBaseSectionRes` to an open of the chart, `chartBaseSectionRes_val_eq`).

`app_relativeProjChart_appLE` compares this with pulling the function back along the structure morphism of the glued relative Proj, then restricting it to an open lying over U and pulling it back to the chart. The result is `chartBaseSectionRes` of the function: the commuting square of the chart over the base (`relativeProjChart_isPullback`) is transported under `appLE` by `appLE_congr`.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProj/ChartBaseSection.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 9 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.RelativeProj.Situation.map_chartBaseSectionRes`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
