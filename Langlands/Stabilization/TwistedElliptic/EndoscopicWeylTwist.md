# Twist-commuting normalizing points and the quotient torus

Module `Langlands.Stabilization.TwistedElliptic.EndoscopicWeylTwist`, namespace
`Langlands.Stabilization.TwistedElliptic.EndoscopicTorus`.

## The base-changed twist

- `geomTwist`: the twist `T.twistT` of the torus, base changed to the algebraic closure, as an
  automorphism of the commutative group scheme `geometric T.R.T`. Its `hom` and `inv` are
  `geomTorusMap T.twistT.hom` and `geomTorusMap T.twistT.inv` (`geomTwist_hom`,
  `geomTwist_inv`).
- `geomT_comp_geomTwist`: `geomT` intertwines `geomTwist` with the base change of the twist
  `L.twist` of the quasi-split group (from `T.restricts`).
- `twistT_comp_norm` and `geomTwist_comp_norm`: the norm to the quotient torus is invariant
  under the twist. By `T.difference`, `x · θ(x)⁻¹` is the image of `x` under `T.image`. That
  image lies in the kernel of the norm because the norm is the quotient by the range of
  `T.image` (`T.quotient`). The identity is then checked on points
  (`GroupScheme.hom_ext_points`).
- `twist_eq_atGeom`: on geometric points, `T.twist` is the evaluation of `geomTwist`.

## Normalizing points

- `moves_of_isNormalizingPoint`: let `n` normalize `geomT` through `σ`, with `σ` commuting
  with `geomTwist` and `σ ≫ N = N ≫ ρ` for the base-changed norm `N` and an automorphism `ρ`
  of the geometric quotient torus. Then `T.Moves T n (torusMulAut ρ)`.
- `carries_of_isNormalizingPoint`: under the same hypotheses, `T.Carries T n (torusMulAut ρ)`.
  The inverse direction applies `moves_of_isNormalizingPoint` to `n⁻¹`, `σ⁻¹` and `ρ⁻¹`.
