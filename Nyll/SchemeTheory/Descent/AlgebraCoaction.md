# Algebra Coaction

Module `Nyll.SchemeTheory.Descent.AlgebraCoaction`.

An overlap isomorphism is written as `C ⊗[R] B ≃ₐ[B] B ⊗[R] C`.
Its diagonal normalization is an equality after the two multiplication maps.
Its triple cocycle compares two explicit maps from `C ⊗[R] (B ⊗[R] B)`
to `B ⊗[R] (B ⊗[R] C)`, using the tensor associator and exchanges of factors.
Evaluating these genuine overlap laws on `c ⊗ 1` and `c ⊗ 1 ⊗ 1` gives
the counit and coassociativity of the native scalar-extension comonad.

## Selected declarations

- `Algebra.Descent.tensorCoaction_apply` (theorem)
- `Algebra.Descent.tensorCoaction_counit` (theorem)
- `Algebra.Descent.tensorCoaction` (definition)
- `Algebra.Descent.tensorSourceDiagonal` (definition)
- `Algebra.Descent.tensorTargetDiagonal` (definition)
- `Algebra.Descent.tensorDescentEquiv` (definition)
- `Algebra.Descent.tensorFirstTransition` (definition)
- `Algebra.Descent.nativeCoactionAxioms` (theorem)
- `Algebra.Descent.tensorCocycleLeft` (definition)
- `Algebra.Descent.nativeCoactionAxioms_of_pointwise` (theorem)
- `Algebra.Descent.tensorCoaction_coassoc` (theorem)
- `Algebra.Descent.tensorCocycleRight` (definition)

## Local dependencies

- `Nyll.SchemeTheory.Descent.FaithfullyFlatAlgebra`

## Source

Adapted from [n-yamaguchi-0729/EtaleCohomology](https://github.com/n-yamaguchi-0729/EtaleCohomology/blob/c89d2c5ce20c8398c2e68c5c159291a934093df9/Nyll/SchemeTheory/Descent/AlgebraCoaction.lean) at `c89d2c5ce20c8398c2e68c5c159291a934093df9`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
