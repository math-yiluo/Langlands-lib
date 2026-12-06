# The quadratic-form dichotomy for a three-generator maximal ideal

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.CaseDichotomy`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a Noetherian local ring with `dim_κ 𝔪/𝔪² = 3` and `dim_κ 𝔪²/𝔪³ = 5`. `exists_generators_and_quadraticRelation` takes three generators of `𝔪` and a nontrivial quadratic relation modulo `𝔪³`, written over `A` as `Σ aₚᵩ xₚxᵩ = Σ bₚᵩᵣ xₚxᵩxᵣ`. The coefficient matrix `a` is upper triangular and has a unit entry on or above the diagonal. `exists_sq_eq_cubicExpansion_or_not_isScalarSqLinear` splits according to whether the residue quadratic form is a scalar multiple of a linear square (case II, `IsScalarSqLinear`). In that case a change of generators gives `x₃²` equal to a cubic expression (`exists_sq_eq_cubicExpansion_of_isScalarSqLinear`); otherwise the original non-square residue form gives case I.

For an upper-triangular non-square form over a field with a nonzero coefficient, `rank_le_one_of_not_isScalarSqLinear` bounds by one the colength of an ideal of `k[y₂, y₃]` whose square contains the dehomogenization `q(1, y₂, y₃)`. It is the contrapositive of `isScalarSqLinear_of_dehomogenized_mem_sq`: colength greater than one forces the scalar-square form. Setting the first variable to zero preserves the scalar-square condition (`IsScalarSqLinear.restrictFirstVar`), so a good coordinate excludes case II (`IsGoodCoordinateForm.not_isScalarSqLinear`). Conversely, `isGoodCoordinateForm_of_upperTriangular` makes the first generator a good coordinate for an upper-triangular form in case I whose first row vanishes.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/CaseDichotomy.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
