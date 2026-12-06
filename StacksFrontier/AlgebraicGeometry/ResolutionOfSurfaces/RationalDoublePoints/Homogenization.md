# Scaling the variables of a homogeneous polynomial

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.Homogenization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`aeval_mul_of_isHomogeneous`: for an algebra S over a commutative semiring R, evaluating a homogeneous degree-n polynomial over R after multiplying every input by c ∈ S multiplies the answer by cⁿ. Each monomial contributes the same factor because its exponent sum is n.

The module docstring also announces a homogenization operator at the first variable and the fact that it is a section of dehomogenization; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/Homogenization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 1 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.dehomogenizeFirst_homogenizeFirst`, `AlgebraicGeometry.dehomogenizeFirst_rename_succ`, `AlgebraicGeometry.exists_isHomogeneous_dehomogenizeFirst_eq`, `AlgebraicGeometry.homogenizeFirst`, `AlgebraicGeometry.isHomogeneous_homogenizeFirst`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
