# Laurent monomial basis of a localized graded piece

Module `StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.LaurentGradedPiece`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let P = R[T₀, …, Tₙ] over a commutative ring R and s a finite set of variable indices. `chartDenom` is T_s = ∏_{i ∈ s} Tᵢ; `twistSections` is the degree-d graded piece of the localization P[1/T_s], as an R-submodule, using the integer-extended grading of P. Its elements are homogeneous fractions p/T_sᴺ with numerator of degree d + N·|s|.

For an integer exponent vector e of total degree d, nonnegative off s, `laurentFrac` represents the Laurent monomial Tᵉ by adding N to each exponent in s, with N = `clearDen s e` large enough to clear the negative entries. `laurentFrac_eq_mk` proves that any sufficient N gives the same fraction. `twistSections_le_span_laurentFrac` expands a homogeneous numerator into polynomial monomials and subtracts the common denominator exponent vector. `linearIndependent_laurentFrac` clears denominators in a finite relation: the resulting polynomial monomials have distinct exponents, so their coefficients vanish. Thus `twistSectionsBasis` is a basis indexed by `laurentMonomials n d s`, and the R-linear equivalence `twistChartEquivTwistSections` sends Laurent coefficient families to the localized graded piece. No domain assumption on R is needed.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/LaurentGradedPiece.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
