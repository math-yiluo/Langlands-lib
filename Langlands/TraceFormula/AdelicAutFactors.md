# Local factors of an adelic automorphism

Let `F` be a number field and `G` a group scheme over `F`. An `F`-automorphism `a` of
`G` induces a topological group automorphism `placeAut F a v` of the point group
`G(F_v)` at every place `v` of `F` (finite or infinite, with `F_v` the completion), and
a topological group automorphism `infiniteAut F a` of the whole infinite adelic point
group `G(F_∞)`. Both are the maps on points induced by `a`, with inverse induced by
`a⁻¹` (`placeAut_inv_apply`).

## Statement

Assume moreover that `G` is affine; this is the hypothesis under which the adelic
projections and inclusions below are defined. For an `F`-automorphism `a` of `G`, let
`adelicAut F a` be the induced automorphism of `G(𝔸_F)`. The proposition
`AdelicAutFactorsStatement F a` is the conjunction of four identities:

- projection to a place: `atPlace v (adelicAut a x) = placeAut a v (atPlace v x)` for
  every place `v` and adelic point `x`;
- insertion from a place: `adelicAut a (ofPlace v y) = ofPlace v (placeAut a v y)` for
  every place `v` and local point `y`;
- projection to the infinite factor:
  `infinite (adelicAut a x) = infiniteAut a (infinite x)`;
- insertion from the infinite factor:
  `adelicAut a (ofInfinite y) = ofInfinite (infiniteAut a y)`.

The theorem `adelicAutFactors` proves it. The projection identities are naturality of
the point map in the coefficient algebra (`atPlace_map`, `affinePointsTarget_naturality`).
The local insertion identity follows by checking all projections with `ext_atPlace`: at
the place `v` both sides project to `placeAut a v y`, and at every other place both
sides project to the identity. The infinite insertion identity is `map_ofInfinite`.

## The cyclic twist and the integral family

Let `L/K` be a finite extension of number fields in one universe, `σ` a `K`-automorphism
of `L`, `W` the Weil restriction of `GL_n` from `L` to `K`, and `α = unitGaloisAut` the
automorphism of `W` induced by `σ`. The family `localIntegralFamily K L n` assigns to
every place `v` of `K` a subgroup of `W(K_v)`: the integral subgroup
`localIntegralSubgroup K L n v` at a finite place, and the whole group at an infinite
place. `unitGalois_placeAut_mem_localIntegralFamily` is the membership equivalence

`placeAut K α v x ∈ localIntegralFamily K L n v ↔ x ∈ localIntegralFamily K L n v`

for every place `v` and every `x` in `W(K_v)`. The implication from right to left is
`twist_mem_localIntegralFamily` for `σ`. The converse applies the same result for `σ⁻¹`,
whose automorphism is `α⁻¹`, to the point `placeAut K α v x`.

These identities are the local covariance and integral-family stability conditions on
the twist that the restricted twisted trace factorization requires.
