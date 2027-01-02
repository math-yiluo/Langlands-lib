# Cup Coefficient Restriction

Module `Nyll.EtaleCohomology.Classical.CupCoefficientRestriction`.

Restriction of scalars preserves the original underlying abelian sheaf.
The actual constant-sheaf comparison therefore supplies the coefficient map
for every homomorphism of commutative rings. Its section calculation retains
the original constant-sheaf adjunction units.

## Selected declarations

- `EtaleCohomology.etaleRestrictCoefficients` (definition)
- `EtaleCohomology.etaleRestrictCoefficientsLeftAdjoint` (theorem)
- `EtaleCohomology.etaleRestrictCoefficientsAdditive` (theorem)
- `EtaleCohomology.coefficientRingHom` (definition)
- `EtaleCohomology.etaleConstantCoefficientHom_unit` (theorem)
- `EtaleCohomology.etaleConstantCoefficientHom` (definition)

## Local dependencies

- `Nyll.EtaleCohomology.Classical.Etale`
- `Nyll.EtaleCohomology.Sites.ConstantCoefficientComparison`

## Source

Adapted from [n-yamaguchi-0729/EtaleCohomology](https://github.com/n-yamaguchi-0729/EtaleCohomology/blob/c89d2c5ce20c8398c2e68c5c159291a934093df9/Nyll/EtaleCohomology/Classical/CupCoefficientRestriction.lean) at `c89d2c5ce20c8398c2e68c5c159291a934093df9`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
