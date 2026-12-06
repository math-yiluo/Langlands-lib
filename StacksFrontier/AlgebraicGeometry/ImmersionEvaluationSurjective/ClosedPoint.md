# Surjectivity of first-order evaluation at closed points

Module `StacksFrontier.AlgebraicGeometry.ImmersionEvaluationSurjective.ClosedPoint`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

At a prime of a field, localization and passage to the residue field are surjective via the structure maps (`IsLocalization.AtPrime.surjective_algebraMap_of_field` and `Ideal.surjective_algebraMap_residueField_of_field`). In scheme notation this gives `surjective_residue_germ_Spec_of_field`. If X is locally of finite type over an algebraically closed field k and `x ∈ X` is closed, the residue field map from the base point is an isomorphism. Thus `surjective_residue_baseGerm` gives surjectivity of the constants onto `κ(x)`, and `exists_sub_baseGerm_mem_maximalIdeal` writes each germ as a constant modulo `𝔪_x`.

For an invertible L, a family `s_j` generating its stalks, and a basis b of a k-vector space V indexed by `Fin (n + 1)`, suppose the resulting morphism `toProjectiveSpaceOfModule b s hs f` to projective space is an immersion. `surjective_evalQuotient_of_isClosed` uses the germ statement in the evaluation criterion to prove that `k^(n + 1) → L_x/𝔪_x²L_x`, `c ↦ ∑ⱼ cⱼ (s_j)_x`, is surjective at each such closed point.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ImmersionEvaluationSurjective/ClosedPoint.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
