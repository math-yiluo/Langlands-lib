# Action Overlap

Module `Nyll.SchemeTheory.Descent.ActionOverlap`.

An action of the cover groupoid on a scheme over the cover gives an actual
isomorphism between the two overlap pullbacks. Its inverse is obtained by
exchanging the two cover coordinates and applying the same action.

## Selected declarations

- `AlgebraicGeometry.pullbackActionFlip` (definition)
- `AlgebraicGeometry.pullbackActionFlip_sq` (theorem)
- `AlgebraicGeometry.pullbackActionOverlapIso_over` (theorem)
- `AlgebraicGeometry.pullbackAction_base` (theorem)
- `AlgebraicGeometry.pullbackActionOverlapIso_hom_fst` (theorem)
- `AlgebraicGeometry.pullbackActionOverlapIso_diagonal` (theorem)
- `AlgebraicGeometry.pullbackActionOverlapIso_inv_fst` (theorem)
- `AlgebraicGeometry.pullbackActionOverlapIso_inv_snd` (theorem)
- `AlgebraicGeometry.pullbackActionOverlapIso_hom_eq_lift` (theorem)
- `AlgebraicGeometry.pullbackActionOverlapIso_hom_snd` (theorem)
- `AlgebraicGeometry.pullbackActionOverlapIso` (definition)

## Local dependencies

- `Nyll.SchemeTheory.Descent.AffineCocycle`

## Source

Adapted from [n-yamaguchi-0729/EtaleCohomology](https://github.com/n-yamaguchi-0729/EtaleCohomology/blob/c89d2c5ce20c8398c2e68c5c159291a934093df9/Nyll/SchemeTheory/Descent/ActionOverlap.lean) at `c89d2c5ce20c8398c2e68c5c159291a934093df9`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
