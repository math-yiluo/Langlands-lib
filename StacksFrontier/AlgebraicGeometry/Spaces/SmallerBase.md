# Smaller Base

Module `StacksFrontier.AlgebraicGeometry.Spaces.SmallerBase`.

Only the *forward* functor of the equivalence of Stacks 04SG is here. Its quasi-inverse is
restriction along `CategoryTheory.Over.map g`. That restriction does preserve algebraic spaces —
Stacks 03I5 part (1), `AlgebraicGeometry.isAlgebraicSpace_relocalizeRestrict` in
`StacksFrontier/AlgebraicGeometry/Spaces/RestrictSmallerBase.lean`, proved there directly rather
than
through Theorem 02WW, which the library does not have — but the unit and counit exhibiting the two
functors as an equivalence are still not assembled, so the equivalence itself is not yet available.
The forward functor is what every relative-property statement of Chapters 100 and 101 — Stacks
03YK and Stacks 026O among them — is written with, and it needs only part (2).

## Selected declarations

- `AlgebraicGeometry.spacesOverSmallerBaseFunctor` (definition)
- `AlgebraicGeometry.relocalizeSheafFunctor` (definition)
- `AlgebraicGeometry.isSheaf_relocalizePresheafFunctor` (theorem)
- `AlgebraicGeometry.smallerBasePresheafForgetIso` (definition)
- `AlgebraicGeometry.spacesOverSmallerBaseFunctor_hom_app_forgetIso_inv_app` (theorem)
- `AlgebraicGeometry.spacesOverSmallerBaseFunctorForgetIso` (definition)
- `AlgebraicGeometry.spacesOverSmallerBaseFunctor_hom_app_left` (theorem)
- `AlgebraicGeometry.smallerBasePresheafEquivalence` (definition)
- `AlgebraicGeometry.relocalizeSheafAdjunction` (definition)
- `AlgebraicGeometry.isAlgebraicSpace_viewOver` (theorem)

## Local dependencies

- `StacksCore.Tactic.StacksAttribute`
- `StacksFrontier.AlgebraicGeometry.Spaces.Extension`
- `StacksFrontier.AlgebraicGeometry.Spaces.Presentation`

## Source

Adapted from [AxiomMath/Stacks](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/Spaces/SmallerBase.lean) at `d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.

## Supplementary bibliographic references

The following entries preserve the original cross-references, in source order. Line numbers refer to the prepared input before conversion.

- Line 177 · sga "3 I 1.4.1" "special case" · sga "3 IV 4.5.2" "special case" — `noncomputable def smallerBasePresheafEquivalence :`
