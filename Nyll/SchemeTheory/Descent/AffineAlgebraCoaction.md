# Affine Algebra Coaction

Module `Nyll.SchemeTheory.Descent.AffineAlgebraCoaction`.

The two affine overlap schemes have coordinate rings `C ⊗[R] B` and
`B ⊗[R] C`. An isomorphism between them over `Spec (B ⊗[R] B)` determines
an actual algebra equivalence by the full faithfulness of `Spec`. Its
linearity follows from the given square over the overlap base. The scheme
diagonal normalization gives the literal diagonal law used by
`Algebra.Descent.tensorCoaction_counit`.

## Selected declarations

- `Algebra.Descent.affineOverlapAlgEquiv` (definition)
- `Algebra.Descent.affineOverlapAlgEquiv_base` (theorem)
- `Algebra.Descent.affineOverlapAlgEquiv_spec` (theorem)
- `Algebra.Descent.affineOverlapSourceBase` (definition)
- `Algebra.Descent.affineOverlapAlgEquiv_diagonal` (theorem)
- `Algebra.Descent.affineOverlapRingEquiv` (definition)
- `Algebra.Descent.affineOverlapTargetBase` (definition)

## Local dependencies

- `Nyll.SchemeTheory.Descent.AlgebraCoaction`

## Source

Adapted from [n-yamaguchi-0729/EtaleCohomology](https://github.com/n-yamaguchi-0729/EtaleCohomology/blob/c89d2c5ce20c8398c2e68c5c159291a934093df9/Nyll/SchemeTheory/Descent/AffineAlgebraCoaction.lean) at `c89d2c5ce20c8398c2e68c5c159291a934093df9`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
