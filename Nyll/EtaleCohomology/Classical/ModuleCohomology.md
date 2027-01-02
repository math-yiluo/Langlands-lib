# Module Cohomology

Module `Nyll.EtaleCohomology.Classical.ModuleCohomology`.

The underlying additive groups are mathlib's `CategoryTheory.Sheaf.H`.
Scalar multiplication is induced by multiplication on the coefficient sheaf.
The module structures are bundled in `ModuleCat`, avoiding competing global
module instances on the underlying Ext groups.

## Selected declarations

- `EtaleCohomology.Classical.coefficientAction_zero` (theorem)
- `EtaleCohomology.Classical.cohomologyModule` (definition)
- `EtaleCohomology.Classical.cohomologyZeroEquiv` (definition)
- `EtaleCohomology.Classical.coefficientAction_naturality` (theorem)
- `EtaleCohomology.Classical.coefficientAction_mul` (theorem)
- `EtaleCohomology.Classical.cohomologyMap` (definition)
- `EtaleCohomology.Classical.forgetCoefficients` (definition)
- `EtaleCohomology.Classical.coefficientAction` (definition)
- `EtaleCohomology.Classical.coefficientAction_add` (theorem)
- `EtaleCohomology.Classical.coefficientAction_one` (theorem)
- `EtaleCohomology.Classical.cohomology` (definition)

## Source

Adapted from [n-yamaguchi-0729/EtaleCohomology](https://github.com/n-yamaguchi-0729/EtaleCohomology/blob/c89d2c5ce20c8398c2e68c5c159291a934093df9/Nyll/EtaleCohomology/Classical/ModuleCohomology.lean) at `c89d2c5ce20c8398c2e68c5c159291a934093df9`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
