# Projections onto the vectors fixed by the compact tails

Let `G` be an affine group scheme over a number field `F`, fix open subgroups `U v` of
`G(F_v)` at all finite places `v`, and let `π` be an action of `G(𝔸_F)` on a complex Hilbert
space `E` by bounded operators. The module defines two orthogonal projections, both instances
of the fixed-vector projection `fixedProjection` of the module `Projection`:

* `tailProjection U π Σ`, for a finite set `Σ` of finite places: the projection onto the
  vectors fixed by `compactTail U Σ` (the adelic points with trivial archimedean component,
  trivial components at the places of `Σ` and components in `U v` at the other finite places);
* `placeProjection U π q`, for a finite place `q`: the projection onto the vectors fixed by
  `U q`, embedded in `G(𝔸_F)` at the place `q` (`ofPlace`).

`tailProjection_apply_eq_self_iff` and `placeProjection_apply_eq_self_iff` characterize the
vectors that the projections fix, and `act_tailProjection` records
`π k ∘ tailProjection U π Σ = tailProjection U π Σ` for `k ∈ compactTail U Σ`.

## Two facts on orthogonal projections

* `starProjection_inf_eq_comp`: if the orthogonal projections `P₁`, `P₂` onto subspaces `M₁`,
  `M₂` commute, then `P₁ ∘ P₂` is the orthogonal projection onto `M₁ ⊓ M₂`. Indeed
  `P₁ P₂ x = P₂ P₁ x` lies in both subspaces, and for `w ∈ M₁ ⊓ M₂`,
  `x − P₁ P₂ x = (x − P₂ x) + (P₂ x − P₁ P₂ x)` is orthogonal to `w`.
* `fixedProjection_comm`: if two groups act on `E` by bounded operators, every operator of the
  first action commutes with every operator of the second, and the first acts by isometries, the projections onto their fixed vectors commute. Each operator of the first
  action commutes with the second projection (by `comp_fixedProjection_of_commute`, its adjoint
  being the operator of the inverse); then the second projection, which is self-adjoint and
  commutes with every operator of the first action, commutes with the first projection, again by
  `comp_fixedProjection_of_commute`.

## Commutation with the action

Assume from now on that `π` acts by isometries. An adelic point `a` commuting with every point
of `compactTail U Σ` gives an operator `π a` commuting with `tailProjection U π Σ`
(`tailProjection_commute`), because `π a` and its adjoint `π a⁻¹` commute with the action of
the subgroup. The archimedean points (`commute_ofInfinite_of_mem_compactTail`) and the points
at a place of `Σ` (`commute_ofPlace_of_mem_compactTail`) commute with `compactTail U Σ`, hence:

* `tailProjection_ofInfinite`: `π (ofInfinite g)` commutes with `tailProjection U π Σ`;
* `tailProjection_ofPlace`: for `p ∈ Σ`, `π (ofPlace p g)` commutes with
  `tailProjection U π Σ`.

For the place projection, `placeProjection_commute` states: if the adelic point `a` commutes
with `ofPlace q k` for every `k ∈ U q`, then `π a` commutes with `placeProjection U π q`. A
point at the place `q` itself satisfies the hypothesis only when it centralizes `U q`, and the
module asserts no commutation of `placeProjection U π q` with the operators of the other
points at `q`: a point of `G(F_q)` that does not normalize `U q` may move a vector fixed by
`U q` to a vector that `U q` does not fix.

## Monotonicity

For `Σ ⊆ Σ'` the fixed vectors of `compactTail U Σ` are fixed by the smaller subgroup
`compactTail U Σ'` (`fixedSubspace_compactTail_le`), so
`tailProjection U π Σ' ∘ tailProjection U π Σ = tailProjection U π Σ`
(`tailProjection_comp_of_subset`) and
`tailProjection U π Σ ∘ tailProjection U π Σ' = tailProjection U π Σ`
(`tailProjection_comp_of_subset'`, from `Submodule.starProjection_comp_starProjection_of_le`).
`tailProjection_idem` records idempotence.

## Peeling off a place

Let `q ∉ Σ`.

* `ofPlace_mem_compactTail`: the points of `U q` embedded at `q` lie in `compactTail U Σ`.
* `inv_ofPlace_mul_mem_compactTail`: for `k ∈ compactTail U Σ`, dividing `k` by its component
  at `q`, embedded at `q`, gives a point of `compactTail U (insert q Σ)`.
* `fixedSubspace_compactTail_eq_inf`: hence a vector is fixed by `compactTail U Σ` exactly when
  it is fixed by `U q` (at `q`) and by `compactTail U (insert q Σ)`; a point `k` of the first
  group factors as `ofPlace q (k_q) · (ofPlace q (k_q)⁻¹ k)`.
* `placeProjection_comm_tailProjection`: for a finite set `Σ'` of finite places and a place
  `q' ∈ Σ'`, the projections `placeProjection U π q'` and `tailProjection U π Σ'` commute
  (`fixedProjection_comm`, since the points at `q'` commute with `compactTail U Σ'`).
* `tailProjection_eq_placeProjection_comp`: therefore, applying the preceding item to
  `q ∈ insert q Σ`,
  `tailProjection U π Σ = placeProjection U π q ∘ tailProjection U π (insert q Σ)`, by
  `starProjection_inf_eq_comp`.

## Hecke operators

`placeProjection_eq_heckeOperator`: let the groups `G(F_v)` at the finite places be second
countable with their Borel measurable structures, let `μ_q` be a Haar measure on `G(F_q)`, let
`U q` be compact, and let the orbit maps `y ↦ π (ofPlace q y) x` be continuous (`π` acts by
isometries, as assumed above). Then the
place projection equals the Hecke operator (`heckeOperator`, integration of the action at `q`)
of the normalized indicator `μ_q(U q)⁻¹ 1_{U q}` (`Hecke.HeckeAlgebra.normalizedIndicator`).
The integrated operator of `1_{U q}` is `μ_q(U q)` times the fixed-vector projection
(`integratedIsometricAction_indicator_subgroup`), and `μ_q(U q) ≠ 0`
(`Hecke.HeckeAlgebra.compactOpen_complex_mass_ne_zero`).

## Twisting

* `mem_compactTail_twist_iff`: let `Θ` be an endomorphism of the group `G(𝔸_F)` whose
  component at every finite place `v` is `θ_v` applied to the component at `v`, for an
  automorphism `θ_v` of `G(F_v)`, and whose archimedean component is an automorphism of the
  archimedean factor applied to the archimedean component. If `θ_v x ∈ U v ↔ x ∈ U v` for all
  `v ∉ Σ` and all `x`, then `Θ k ∈ compactTail U Σ ↔ k ∈ compactTail U Σ` for all `k`.
* `tailProjection_twist`: let `Θ` be an automorphism of `G(𝔸_F)` with
  `Θ k ∈ compactTail U Σ ↔ k ∈ compactTail U Σ` for all `k`, let `I` be a norm-preserving
  bounded operator on `E` with `I ∘ π a = π (Θ a) ∘ I` for all `a`, and let `I'` be a bounded
  operator with `I ∘ I' = 1`. Then `I` commutes with `tailProjection U π Σ`: `I` and `I'` map
  fixed vectors of `compactTail U Σ` to fixed vectors, and `comp_fixedProjection_of_isometry`
  applies. This statement does not assume that `π` acts by isometries.
