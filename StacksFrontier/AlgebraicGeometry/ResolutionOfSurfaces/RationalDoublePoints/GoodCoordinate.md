# Linear squares and good coordinates

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.GoodCoordinate`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The predicate `IsScalarSqLinear` is expressed by equality of diagonal coefficients and of the sums of opposite off-diagonal coefficients with those of a scalar times a linear square. It does not require division by two. Transport of a form along any linear substitution (`transportForm`) preserves this property (`IsScalarSqLinear.transportForm`), and a substitution with a right inverse also reflects it (`isScalarSqLinear_transportForm_iff`; over a field, an invertible matrix, `isScalarSqLinear_transportForm_matrix_iff`). Reindexing variables by a permutation preserves and reflects it (`isScalarSqLinear_comp_perm_iff`). Over a field, for a nonzero upper triangular matrix the scalar and the linear form are nonzero (`IsScalarSqLinear.exists_ne_zero_of_upperTriangular`).

`IsGoodCoordinateForm`: the first coordinate is good when setting its variable to zero (`restrictFirstVar`) leaves a form that is not a scalar times a linear square. If the original form is not such a square and the first row and column are zero, then the first coordinate is good (`isGoodCoordinateForm_of_not_isScalarSqLinear`). This criterion does not itself produce a suitable choice of generators of a given local ring.

The module docstring also announces the equivalence with `c · (Σᵢ lᵢtᵢ)²`, invariance under scaling, propagation of good coordinates and their independence of the other generators; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/GoodCoordinate.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 24 declarations of the source file 17 are kept. The 7 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.IsGoodCoordinateForm.of_restrictFirstVar_eq`, `AlgebraicGeometry.IsScalarSqLinear.exists_sum_eq_mul_sq`, `AlgebraicGeometry.IsScalarSqLinear.smul`, `AlgebraicGeometry.isGoodCoordinateForm_smul_iff`, `AlgebraicGeometry.isGoodCoordinateForm_transportForm_iff_of_first_row`, `AlgebraicGeometry.isScalarSqLinear_smul_iff`, `AlgebraicGeometry.sum_quadratic_eq_mul_sq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
