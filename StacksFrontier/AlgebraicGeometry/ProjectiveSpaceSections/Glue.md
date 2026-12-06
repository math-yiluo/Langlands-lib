# Gluing a projective morphism from ratios of sections

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpaceSections.Glue`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For n+1 sections of an invertible module L, `ratioOn` gives sₖ/sᵢ on an open contained in the nonvanishing open of sᵢ. `homOn` evaluates the homogeneous coordinates at those ratios, and `appTop_homOfLE_chartRatio` and `appTop_homOfLE_comp_chartHom` identify these with the restrictions of `chartRatio` and `chartHom` from the entire chart.

On an overlap of the i and j charts the ratio sⱼ/sᵢ is a unit (`isUnit_ratioOn`, `transitionUnit`). Multiplying the coordinate functions of chart j by this unit gives those of chart i (`ratioOn_eq_transitionUnit_mul`). Consequently evaluations of a homogeneous polynomial of degree d differ by the d-th power of that unit (`homOn_eq_transitionUnit_pow_mul`), and the corresponding maps to projective space agree. `homOfLE_comp_chartMorphism_eq` gives the overlap equality and `pullback_fst_comp_chartMorphism` puts it in the form used for gluing.

If the nonvanishing opens cover X (the hypothesis `⨆ i, nonvanishingChart L (s i) = ⊤`, giving the open cover `chartCover`), `morphismAtUniverse` glues these local maps to an absolute projective-space morphism, and its restriction to each chart is the specified chart morphism (`nonvanishingChart_ι_morphismAtUniverse`). The module docstring also announces a lift of this morphism to ℙⁿ_S along a morphism X → S; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpaceSections/Glue.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 15 are kept. The 4 left out are not needed by the results for which the extract is made: `Stacks.ProjectiveSpaceSections.morphismOver`, `Stacks.ProjectiveSpaceSections.morphismOver_fst`, `Stacks.ProjectiveSpaceSections.morphismOver_toIntegralAtUniverse`, `Stacks.ProjectiveSpaceSections.ratioOn_le_rfl`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
