# The vanishing bound in top degree

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.TopDegreeVanishing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `n = m + 1 > 0` and `R` commutative, `isZero_twistCohomology_top_of_lt` proves `Hⁿ(ℙⁿ_R, 𝒪(d)) = 0` whenever `d > -n - 1`. The top-degree isomorphism of Serre's calculation identifies it with the `R`-dual of the polynomial chart of degree `-d - n - 1`. This degree is negative, so the polynomial chart and its dual are zero. The result does not cover dimension zero.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/TopDegreeVanishing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
