# Rank-one residue quadratics and the cubic normal form

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.CaseTwoAlternative`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`sum_quadratic_congr_of_symm` shows that the diagonal and the sums of opposing off-diagonal coefficients determine a quadratic expression in commuting elements. `coeffs_of_eq_smul_sq_affineLinear` compares the six coefficients of a dehomogenized ternary quadratic with those of a scalar multiple of an affine linear square. If some coefficient is nonzero, the scalar and affine linear expression give a nonzero homogeneous square presentation. `exists_rankOne_of_dehomogenized_mem_sq` supplies such a presentation when the coefficient matrix has a nonzero entry on or above the diagonal and the dehomogenization belongs to the square of an ideal of colength greater than one.

For a quadratic relation `Σ aₚᵩ xₚxᵩ = Σ bₚᵩᵣ xₚxᵩxᵣ` with upper-triangular `a` on three generators of the maximal ideal of a local ring, `exists_sq_eq_cubicExpansion_of_rankOne_residue` converts a rank-one residue presentation with nonzero scalar and nonzero linear form into new generators for which the last generator squared equals a cubic expression. Lift the symmetric rank-one matrix, symmetrize it in upper-triangular form, and absorb coefficient differences in the maximal ideal into the cubic terms. An invertible change of generators then moves the linear form to the last coordinate. The argument uses diagonal and doubled cross coefficients, without dividing by two.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/CaseTwoAlternative.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
