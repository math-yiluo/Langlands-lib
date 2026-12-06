# The whole-base chart of relative Proj over an affine scheme

Module `StacksFrontier.AlgebraicGeometry.ProjBundleProjectiveSpace.AffineBase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The inclusion of the top open of a scheme S is an isomorphism (`isIso_ι_top`). If this open is affine, `isIso_chart_top` shows that, for a graded algebra 𝒜 over S, the chart `Proj Γ(⊤, 𝒜) ⟶ Proj_S(𝒜)` over it is an isomorphism. The chart square is Cartesian over the top-open inclusion, so the result follows by base change. The module docstring also announces the resulting isomorphism over the base and its form for the assembled relative Proj, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjBundleProjectiveSpace/AffineBase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeProjAffineBase.exists_iso_relativeProj_of_isAffine`, `Stacks.AlgebraicGeometry.RelativeProjAffineBase.topChartIso`, `Stacks.AlgebraicGeometry.RelativeProjAffineBase.topChartIso_hom_relativeProjToBase`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
