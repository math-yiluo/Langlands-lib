# Exact coefficients on an adelic point with integral tail

`unitSpace_tail_coefficient` proves `UnitSpaceTailCoefficientIdentity` for
an isometric adelic representation with continuous orbit maps. Take normalized smooth rank-one local
operators whose lifts define the unit projection `Q` for a finite set `S`.
Outside `S` the local operators are the normalized averages of the compact
open levels. Suppose an adelic point is written as its archimedean component,
a product of local insertions indexed by a finite set `T ⊇ S`, and a point
in the compact tail relative to `T`. For `Q x = x`, the coefficient
`⟪Q†y, π(g)x⟫` is the product of the local coefficients over `T` times
`⟪y, π(g∞)x⟫`.

`unitProjection_eq_of_subset` rewrites `Q` using the places of `T`. The
projection onto compact-tail fixed vectors commutes with the finite product
of local operators, so a `Q`-fixed vector is also fixed by the compact tail
for `T`. Commute the archimedean component past the finite block and apply
`unitSpace_coefficient_product` at `T`. The tail then acts trivially on
`x`, and the archimedean action preserves the `Q`-fixed space. The adjoint
identity gives the stated archimedean coefficient.

If every adelic point lies in the prescribed integral levels at almost
every finite place, `unitSpace_adelic_coefficient_product` applies the
tail identity after enlarging the finite set to include all exceptions.
The normalized coefficient of the compact average is one on its level.
Thus the product over this enlarged finite set is the finite-support
product of all local coefficients, the coefficient factorization used
by Godement–Jacquet in the proof of Corollary 13.8, printed pp. 180–181.
