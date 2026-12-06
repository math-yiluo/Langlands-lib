# Degree of the exceptional twist and the cotangent space

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.ExceptionalTwistDegree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For the exceptional curve `E` of the blowup in the maximal ideal in a rational singularity situation, `isZero_cohomologyOverField_curveTwistSheaf_one` and its dimension form give `h¹(E, 𝒪_E(n)) = 0` for `n ≥ 0`. `finrank_cohomologyOverField_curveTwistSheaf_zero` computes `h⁰(E, 𝒪_E(n))` as the residue-field dimension of any `κ`-vector space `Q` given with an `A`-linear identification with `𝔪ⁿ/𝔪·𝔪ⁿ`; the `A`-linear isomorphism of the sections with the graded piece becomes `κ`-linear because both `A`-actions factor through `κ` (`globalFunctionsCurve_eq_comp_residue`). For the unit module, the two dimensions are `1` and `0`.

`gradedPieceOneEquivCotangentSpace` identifies the first graded piece with the cotangent space, and `invertibleCurveDegree_curveTwistSheaf_one` gives `deg 𝒪_E(1) = dim_κ(𝔪/𝔪²) − 1` by subtracting Euler characteristics on the proper curve, cohomology above degree one vanishing. Since `dim A = 2`, `two_le_finrank_cotangentSpace` gives `dim_κ(𝔪/𝔪²) ≥ 2`, and `isRegularLocalRing_iff_finrank_cotangentSpace_eq_two` detects regularity by equality with two. `two_le_invertibleCurveDegree_curveTwistSheaf_one` gives degree at least two when `A` is not regular. The module docstring announces clause (3) of Tag 0B63, `deg 𝒪_E(1) ≥ 1` with equality only for regular `A`, as results of the file; they are not stated in it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/ExceptionalTwistDegree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 16 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.BlowUpDualizing.isRegularLocalRing_of_invertibleCurveDegree_curveTwistSheaf_one_eq_one`, `AlgebraicGeometry.BlowUpDualizing.one_le_invertibleCurveDegree_and_isRegularLocalRing_of_eq_one`, `AlgebraicGeometry.BlowUpDualizing.one_le_invertibleCurveDegree_curveTwistSheaf_one`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
