# Characterizing relative Proj by its affine-base charts

Module `StacksFrontier.AlgebraicGeometry.ProjBundleProjectiveSpace.Descent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Fix a graded algebra `𝒜` on S in the relative Proj construction, and a morphism `p : Y → S`. A `ChartFamily` specifies a map `Proj Γ(U, 𝒜) → Y` for each affine open U of S, with a Cartesian square over `U ↪ S` and compatibility with the transitions of the affine chart functor. It is a cocone; `ChartFamily.desc` is the induced map `Proj_S𝒜 → Y`, restricting to the prescribed maps by `chart_desc` and lying over S by `desc_comp`.

The chart maps into Y are open immersions with images `p⁻¹(U)`. Both chart squares over U are Cartesian, so the comparison restricts to the identity of the absolute chart (`isPullback_chart_desc`). These opens cover Y; the comparison is therefore an isomorphism by locality on the target (`isIso_desc`), yielding `ChartFamily.iso` and its base compatibility `iso_hom_comp`. This characterizes the glued Proj once the chart data on Y are supplied. The module docstring also lists a lemma that the isomorphism carries each chart of `Proj_S𝒜` to the given chart of Y; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjBundleProjectiveSpace/Descent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 19 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.RelativeProjDescent.ChartFamily.chart_iso_hom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
