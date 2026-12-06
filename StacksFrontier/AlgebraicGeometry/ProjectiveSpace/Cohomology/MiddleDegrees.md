# Contraction of the Laurent Čech complex

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.MiddleDegrees`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For Laurent cochains indexed by subsets of the `n + 1` variables (`LaurentCochain`), `laurentCechDiff` is the alternating sum over deletions and `laurentCechDiff_comp_self` cancels the two orders of each double deletion. `laurentCechCochains R n d q` restricts the support to subsets of size `q + 1` and to exponent vectors of total degree `d` nonnegative outside the indexing subset.

`laurentCechHomotopy` splits coefficients by the first variable with nonnegative exponent (`IsFirstNonneg`) and inserts that index in the source component, with the Čech sign. On cochains whose supported exponent vectors each have such an index, `laurentCechDiff_laurentCechHomotopy_add` proves `dh + hd = 1` by cancellation of the off-diagonal terms and partition of the coefficients by that first index. Below top degree all supported monomials have a nonnegative exponent: every indexing subset is proper. Hence `exists_laurentCechDiff_eq` and `range_laurentCechDiffRestrict` give exactness in degrees `q + 1 < n`, for every `d`. Cochain modules above `n` are zero (`laurentCechCochains_eq_bot`).

For `0 < n`, `laurentCechCohomologyZeroEquiv` identifies degree-zero cocycles with the polynomial chart: the pairwise differences force all singleton components equal. At the top, for `n = m + 1`, `range_laurentTopCechDiff` identifies the image at the full set with the image of `topCechDiff`, the sum of the charts missing one variable. The contraction does not apply to monomials with all exponents negative.

The module docstring also announces the vanishing in every positive degree for `-n ≤ d` and the vanishing of the degree-zero cohomology for `d < 0`; those results are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/MiddleDegrees.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 54 declarations of the source file 49 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.ProjectiveSpace.Cohomology.exists_laurentCechDiff_eq_of_le`, `Stacks.ProjectiveSpace.Cohomology.exists_nonneg_of_mem_laurentCechCochains_of_le`, `Stacks.ProjectiveSpace.Cohomology.isFirstNonneg_iff`, `Stacks.ProjectiveSpace.Cohomology.ker_laurentCechDiffRestrict_zero_eq_bot`, `Stacks.ProjectiveSpace.Cohomology.range_laurentCechDiffRestrict_of_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
