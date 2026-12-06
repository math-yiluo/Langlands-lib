# Top and vanishing cases of the Laurent Čech complex

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.TwistCechCases`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For dimension `n = m + 1 > 0`, the only size-`(n + 1)` index set is the full set of variables (`eq_univ_of_card_eq`). `topCochainEquiv` evaluates a degree-`n` cochain there and inverts evaluation by extension by zero. `map_range_laurentCechDiffRestrict_top` carries the previous differential's image to the image of `topCechDiff`, the signed sum of the charts omitting one variable. Passing to quotients and applying `topCechCohomologyDualEquiv` yields `laurentCechCohomologyTopEquiv`, from the top cokernel to the `R`-dual of the degree-`(-n-1-d)` polynomial chart.

`range_laurentCechDiffRestrict_of_ne` proves the image equals the next kernel at each positive degree `q + 1 ≠ n`: below `n` use the monomial contraction; above `n` the cochain module is zero. Unlike the top-degree results, this one holds for every `n`.

The module docstring also announces a structure bundling the three cases (degree zero, the vanishing degrees and the top degree) and its construction; they are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/TwistCechCases.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 9 are kept. The 9 left out are not needed by the results for which the extract is made: `Stacks.ProjectiveSpace.Cohomology.TwistCechCohomology`, `Stacks.ProjectiveSpace.Cohomology.TwistCechCohomology.ctorIdx`, `Stacks.ProjectiveSpace.Cohomology.TwistCechCohomology.degreeTop`, `Stacks.ProjectiveSpace.Cohomology.TwistCechCohomology.degreeZero`, `Stacks.ProjectiveSpace.Cohomology.TwistCechCohomology.mk`, `Stacks.ProjectiveSpace.Cohomology.TwistCechCohomology.vanishing`, `Stacks.ProjectiveSpace.Cohomology.laurentCechCohomologyTopPolynomialEquiv`, `Stacks.ProjectiveSpace.Cohomology.topCochainEquiv_symm_apply_apply`, `Stacks.ProjectiveSpace.Cohomology.twistCechCohomology`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
