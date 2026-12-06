# The Laurent Čech cochain complex and its homology

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.TwistCechComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`laurentCechComplex` packages the Laurent cochains of fixed twist `d` as a cochain complex of `R`-modules, with consecutive differential `laurentCechDiffRestrict`. Squaring the differential to zero (`laurentCechDiffRestrict_comp_self`) follows from the ambient signed-deletion identity. `exactAt_laurentCechComplex` and `isZero_homology_laurentCechComplex` give exactness and vanishing in positive degrees other than `n` by the image–kernel criterion.

For `n = m + 1 > 0`, `homologyZeroIso` identifies degree-zero homology with the polynomial chart in degree `d`, because no differential enters that degree and the singleton cocycles are diagonal. `homologyTopIso` identifies degree-`n` homology with the `R`-dual of the polynomial chart in degree `-n-1-d`, because the outgoing differential vanishes and the preceding differential has the computed Laurent cokernel. These are the complex's categorical homology objects in cohomological grading, prior to comparison with sheaf cohomology. The module docstring also announces a structure bundling the three cases and its construction; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/TwistCechComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 10 are kept. The 7 left out are not needed by the results for which the extract is made: `Stacks.ProjectiveSpace.Cohomology.TwistCechComplexCohomology`, `Stacks.ProjectiveSpace.Cohomology.TwistCechComplexCohomology.ctorIdx`, `Stacks.ProjectiveSpace.Cohomology.TwistCechComplexCohomology.degreeTop`, `Stacks.ProjectiveSpace.Cohomology.TwistCechComplexCohomology.degreeZero`, `Stacks.ProjectiveSpace.Cohomology.TwistCechComplexCohomology.mk`, `Stacks.ProjectiveSpace.Cohomology.TwistCechComplexCohomology.vanishing`, `Stacks.ProjectiveSpace.Cohomology.twistCechComplexCohomology`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
