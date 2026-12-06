# Coefficient scalars under the projective chart comparison

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.ChartSectionsLinear`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`coeffToGlobalSections` pulls coefficients R to global functions on polynomial projective space. Over D₊(f) this function agrees with the image of the coefficient under the degree-zero localization map to sections (`res_coeffToGlobalSections`); both evaluate as the constant fraction at every point. `coeffToChartSections` gives that restriction for the product of variables defining a chart.

For a nonempty chart, `chartSectionsAddEquivTwistChart_smul` proves that multiplying a section of 𝒪(d) by this restricted function corresponds to multiplying its Laurent coefficients by the given scalar in R. It compares the structure-sheaf module action with the coefficient map through the degree-zero localization. The theorem states compatibility for the additive equivalence; no separately bundled R-linear equivalence of sections with monomial charts is defined here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/ChartSectionsLinear.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 10 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.ProjectiveSpace.Cohomology.awayToSection_smul`, `Stacks.ProjectiveSpace.Cohomology.chartSectionsLinearEquivTwistChart`, `Stacks.ProjectiveSpace.Cohomology.chartSheafSectionsBaseModule`, `Stacks.ProjectiveSpace.Cohomology.coe_chartSectionsLinearEquivTwistChart`, `Stacks.ProjectiveSpace.Cohomology.coeffToChartSections_smul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
