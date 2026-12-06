# Embedding dimension three for rational double points

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalDoublePoints.EmbeddingDimensionThree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Noetherian local ring, `IsLocalRing.length_quotient_pow_succ_eq_add_finrank_gradedPiece` states ℓ(A/𝔪ⁿ⁺¹) = ℓ(A/𝔪ⁿ) + dim_κ(𝔪ⁿ/𝔪ⁿ⁺¹). By `BlowUpDualizing.finrank_cotangentSpace_eq_three_of_isGorensteinLocalRing`, in a rational singularity situation (Tag 0B4W) with Gorenstein, nonregular base ring, the cotangent space has dimension three. The proof uses the Hilbert function dim_κ(𝔪ⁿ/𝔪ⁿ⁺¹) = n(e − 1) + 1, with e the cotangent dimension, from another file: a two-dimensional Gorenstein local ring with this Hilbert function has e − 1 ≤ 2, and nonregularity gives e ≥ 3.

Applying this to the identity modification attached to a rational double point situation, `RationalDoublePointSituation.finrank_cotangentSpace_eq_three` gives cotangent dimension three, `RationalDoublePointSituation.exists_span_range_eq_maximalIdeal` three generators of the maximal ideal, and `RationalDoublePointSituation.finrank_gradedPiece_eq_two_mul_add_one` the formula dim_κ(𝔪ⁿ/𝔪ⁿ⁺¹) = 2n + 1. The module docstring also announces that three is the minimal number of generators; that result is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalDoublePoints/EmbeddingDimensionThree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RationalDoublePointSituation.spanFinrank_maximalIdeal_eq_three`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
