# Projections onto fixed vectors of isometric actions

Let `τ` be an action of a group `K` on a complex Hilbert space `E` by bounded operators.

## Fixed vectors

`fixedSubspace τ` is the subspace of vectors `x` with `τ k x = x` for every `k`
(`mem_fixedSubspace`). It is closed (`isClosed_fixedSubspace`), as an intersection of closed
sets, hence complete, and `fixedProjection τ` is the orthogonal projection onto it
(`Submodule.starProjection`). It is idempotent (`fixedProjection_idem`), its values are fixed
(`fixedProjection_mem`, so `τ k ∘ fixedProjection τ = fixedProjection τ`,
`act_fixedProjection`), and it is the identity exactly on the fixed vectors
(`fixedProjection_eq_self_iff`).

## Commutation

`comp_starProjection_of_adjoint`. Let `M` be a subspace with an orthogonal projection `P_M`,
and let `B`, `C` be bounded operators with `⟪B x, y⟫ = ⟪x, C y⟫` for all `x`, `y`, both
mapping `M` into `M`. Then `B ∘ P_M = P_M ∘ B`. Indeed `B (P_M x) ∈ M`, and for `w ∈ M`,
`⟪B x − B (P_M x), w⟫ = ⟪x − P_M x, C w⟫ = 0` because `C w ∈ M`; so `B (P_M x)` is the
orthogonal projection of `B x`.

Assume from now on that `τ` acts by isometries. Then `τ k` is adjoint to `τ k⁻¹`
(`inner_act_left`: `⟪τ k x, y⟫ = ⟪x, τ k⁻¹ y⟫`, from the polarization identity
`LinearMap.norm_map_iff_inner_map_map`). Consequences:

* `fixedProjection_act`: `fixedProjection τ ∘ τ k = fixedProjection τ`, since for a fixed `w`,
  `⟪τ k x − x, w⟫ = ⟪x, τ k⁻¹ w − w⟫ = 0`;
* `comp_fixedProjection_of_commute`: a bounded operator `B` that commutes with every `τ k` and
  has an adjoint `C` (`⟪B x, y⟫ = ⟪x, C y⟫`) commuting with every `τ k` commutes with
  `fixedProjection τ` (both `B` and `C` preserve the fixed vectors, so
  `comp_starProjection_of_adjoint` applies; this statement does not use that `τ` acts by
  isometries);
* `comp_fixedProjection_of_isometry`: a norm-preserving bounded operator `B` with a bounded
  right inverse `Binv` (`B ∘ Binv = 1`), both mapping fixed vectors to fixed vectors, commutes
  with `fixedProjection τ` (`Binv` is then the adjoint of `B`, again by polarization). This
  statement does not use that `τ` acts by isometries.

## Averaging over a subgroup

`integratedIsometricAction_indicator_subgroup`. Let `G` be a group with a measurable structure
for which multiplication is measurable and with a left-invariant measure `η`, let `τ` be an
isometric action of `G` on `E` with almost everywhere strongly measurable orbit maps
`g ↦ τ g x`, and let `K` be a
measurable subgroup whose indicator `1_K` is `η`-integrable. Then the integrated operator
`∫ 1_K(g) τ(g) dη(g)` (`Analysis.integratedIsometricAction`) equals
`η(K) · fixedProjection (τ|K)`.

Proof. Write `R` for the integrated operator. Its values are `K`-fixed: for `k ∈ K`,
`τ k (R x) = ∫ 1_K(g) τ(k g) x dη(g) = ∫ 1_K(k⁻¹ g) τ(g) x dη(g)` by left invariance of `η`
(`integral_mul_left_eq_self`), and `1_K(k⁻¹ g) = 1_K(g)`. For a fixed vector `m`,
`⟪m, τ g x⟫ = ⟪τ g m, τ g x⟫ = ⟪m, x⟫` for `g ∈ K`, so `⟪m, R x⟫ = η(K) ⟪m, x⟫`. Hence the
difference `d = R x − η(K) · fixedProjection x` is fixed and orthogonal to all fixed vectors
(because `x − fixedProjection x` is), so `⟪d, d⟫ = 0`.

For a compact open subgroup `K` of a locally compact group with Haar measure this is the
classical fact that the Hecke operator of the normalized indicator `η(K)⁻¹ 1_K` is the
projection onto the `K`-fixed vectors.
