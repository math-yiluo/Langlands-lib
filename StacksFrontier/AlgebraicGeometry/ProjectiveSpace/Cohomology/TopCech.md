# Complementary exponent vectors for top Čech cohomology

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.TopCech`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `n + 1` variables and `d : ℤ`, `negativeLaurentMonomialsEquiv` bijects the vectors `e` of total degree `d` with every entry negative (`negativeLaurentMonomials n d`) and the vectors of total degree `-d - (n + 1)` with every entry nonnegative (`laurentMonomials n (-d - (n + 1)) ∅`). It sends `eᵢ` to `-eᵢ - 1`, and the same transformation is the inverse. The total degree changes by negating the sum and subtracting one for each of the `n + 1` coordinates. The bijection is of monomial index sets, including when both are empty.

The module docstring also announces the resulting identification of the top Čech cohomology with the polynomial chart of degree `-d - n - 1`, and its rank; that identification is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/TopCech.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.ProjectiveSpace.Cohomology.negativeTwistPartLinearEquiv`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
