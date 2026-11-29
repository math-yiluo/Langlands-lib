# The archimedean factor

This module constructs the archimedean factor of an irreducible isometric representation of
`G(𝔸_F)` from rank-one local operators at finitely many finite places. It plays the role of the
archimedean tensor factor in Flath's restricted tensor product decomposition
(D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure Math. 33,
part 1 (1979), 179–183). Instead of building a tensor product, the archimedean factor is taken
to be the image of an explicit idempotent `Q` built from the finite places.

## Decomposition of adelic points

In this section `G` is an affine group scheme over a number field `F`.

`exists_list_split`: for a list `l` of finite places without repetitions and an adelic point
`b`, there is `k` with `b = (∏_{p ∈ l} ofPlace p (b_p)) · k`. Here `k` has the same archimedean
component as `b`, is trivial at the places of `l`, and agrees with `b` at all other finite
places. Proof by induction on `l`, multiplying by `ofPlace p (b_p)⁻¹` at the head place.

`exists_tail_decomposition`: let `U v` be open subgroups at the finite places such that every
adelic point has its `v`-component in `U v` for almost all `v`. Then for every finite set `S0`
and every adelic point `a`, there are a finite set `S ⊇ S0` and `k ∈ compactTail U S` with
`a = ofInfinite (a_∞) · ((∏_{p ∈ S} ofPlace p (a_p)) · k)`. Take
`S = S0 ∪ {v | a_v ∉ U v}` and apply `exists_list_split` to `ofInfinite (a_∞)⁻¹ · a`.

## The unit projection

Setting: `G` is an affine group scheme locally of finite type over the number field `F`, and
the groups `G(F_p)` at the finite places carry their Borel measurable structures. `π` is an
action of `G(𝔸_F)` by isometries on a complex Hilbert space `E` with continuous orbit maps. The
`ρ p` are admissible representations of the `G(F_p)`; `U p` are compact open subgroups and
`μp p` Haar measures. Four statements below (`unitProjection_ne_zero`, `unitSpace_nontrivial`,
`unitAction_isTopologicallyIrreducible`, `unitAction_isotypy`) assume in addition that the
groups `G(F_p)` are locally compact and totally disconnected; this is said at each of them. `Ebad` is a finite set of finite places, and
`ψ p`, `w p` are linear functionals and vectors.

`unitProjection`: the operator `Q = (∏_{p ∈ Ebad} Y_p (ψ p ⊗ w p)) ∘ E_{Ebad}`. Here
`Y_p = localOperator` is the operator on `E` of a Hecke endomorphism at `p`, the product is
`localProd` over the list `Ebad.toList`, and `E_{Ebad} = tailProjection U π Ebad` is the
orthogonal projection onto the vectors fixed by `compactTail U Ebad`. `unitSpace` is the closed
subspace `M₀ = ker (1 - Q)` of `Q`-fixed vectors (`mem_unitSpace`).

The following results assume:

* the `ρ p` are irreducible;
* their occurrences in `E` separate operators (`OccurrencesSeparate`);
* `ψ p (w p) = 1`, and `ψ p ⊗ w p` satisfies `IsSmoothFiniteRank`;
* `ψ p ⊗ w p` is the Hecke action of the normalized indicator of `U p` for `p ∉ Ebad`.

* `isHecke_rankOne`: each `ψ p ⊗ w p` is a Hecke operator.
* `unitProjection_eq_of_subset`: for every finite `S ⊇ Ebad`,
  `(∏_{p ∈ S} Y_p (ψ p ⊗ w p)) ∘ E_S = Q`, by `localProd_comp_tailProjection_of_subset`.
* `localProd_comm_tailProjection`: `E_S` commutes with `∏_{p ∈ S} Y_p (ψ p ⊗ w p)`, since
  `E_S` commutes with the action of `G(F_p)` for `p ∈ S`.
* `unitProjection_idem`: `Q ∘ Q = Q`. It uses `E_S² = E_S` and
  `(ψ ⊗ w) ∘ (ψ ⊗ w) = ψ(w) · ψ ⊗ w = ψ ⊗ w`, taken place by place (`localProd_comp_localProd`).
* `act_ofInfinite_comm`, `unitProjection_ofInfinite`: archimedean points commute with points at
  finite places, so `Q` commutes with `π (ofInfinite g)`.
* `unitProjection_ne_zero`: if the groups `G(F_p)` are locally compact and totally
  disconnected and `E_{Ebad} ≠ 0`, then `Q ≠ 0` (`localProd_comp_ne_zero`).
* `unitProjection_sandwich`: assume every adelic point has its `v`-component in `U v` for all
  but finitely many finite places `v` (hypothesis `hev`). Then for every adelic point `a` there
  is a scalar `c` with `Q ∘ π(a) ∘ Q = c · π(ofInfinite a_∞) ∘ Q`. Write
  `a = ofInfinite (a_∞) · (∏_{p ∈ S} ofPlace p (a_p)) · k` as in `exists_tail_decomposition`
  (which needs `hev`), with `S ⊇ Ebad` and `k ∈ compactTail U S`, and replace `Q` by its
  expression over `S`. Then:
  * `π(k)` commutes with the local operators at `S` and `π(k) E_S = E_S`;
  * `π(ofInfinite a_∞)` and the `π(ofPlace p a_p)` commute with `E_S`;
  * `localProd_sandwich` gives
    `(∏ Y_p(ψ_p ⊗ w_p)) (∏ π(a_p)) (∏ Y_p(ψ_p ⊗ w_p)) = (∏_p ψ_p(ρ_p(a_p) w_p)) · ∏ Y_p(ψ_p ⊗ w_p)`.
  The scalar is `c = ∏_{p ∈ S} ψ p (ρ p (a_p) (w p))`.
* `unitProjection_apply_of_mem`, `unitProjection_mem`: `Q` fixes `M₀` and maps into `M₀`.
* `unitSpace_invariant`: `M₀` is invariant under `π ∘ ofInfinite`.

`unitAction`: the action `σ` of `G(F_∞)` on `M₀` obtained by restricting `π ∘ ofInfinite`
(`IsotypicTrace.restrictAction`). It preserves norms (`unitAction_norm`), has continuous orbit
maps (`unitAction_continuous`), and is jointly continuous (`unitAction_isContinuousRepresentation`,
by `continuous_unitaryAction`).

`unitSpace_irreducible`: assume the cofinite membership hypothesis `hev` of
`unitProjection_sandwich`, and that `E` has no closed `π`-invariant subspaces other than `0` and
`E`. Then every closed subspace `N ≤ M₀` invariant under `π ∘ ofInfinite` is `0` or `M₀`. If
`N ≠ 0`, the closed span `W` of the `π(a) n` (`n ∈ N`) is `π`-invariant and nonzero, so
`W = E`. By the sandwich identity, `Q (π(a) n) = c · π(ofInfinite a_∞) n ∈ N` for `n ∈ N`.
Since `N` is closed, `Q` maps all of `W = E` into `N`, so `M₀ = Q(E) ⊆ N`.

`inner_map_map_of_norm`: a norm-preserving operator preserves inner products.

`unitSpace_nontrivial`: if the groups `G(F_p)` are locally compact and totally disconnected
and `E_{Ebad} ≠ 0`, then `M₀ ≠ 0`, as `Q ≠ 0` maps into `M₀`.

`unitAction_isTopologicallyIrreducible`: in addition to the standing assumptions above (and
compactness of the `U p`), assume:

* the groups `G(F_p)` at the finite places are locally compact and totally disconnected;
* `E` has no closed `π`-invariant subspaces other than `0` and `E`;
* every adelic point has its `v`-component in `U v` for all but finitely many finite places `v`
  (hypothesis `hev`);
* the tail projection `E_{Ebad}` is nonzero (hypothesis `h0`).

Then the action `σ` is topologically irreducible. This follows from `unitSpace_nontrivial`,
`unitSpace_irreducible` and `IsotypicTrace.restrictAction_irreducible`. The last hypothesis
cannot be dropped: if `E_{Ebad} = 0` then `Q = 0` and `M₀ = 0`, which is not topologically
irreducible.

`exists_ofInfinite_split`: every adelic point is `ofInfinite y · c` with `c` commuting with all
`ofInfinite y'`. Take `y = a_∞` and `c = ofInfinite (a_∞)⁻¹ · a`, whose archimedean component
is trivial (`commute_infinite_of_projection_one`).

`unitAction_isotypy`: under the same hypotheses (local compactness and total disconnectedness
of the `G(F_p)`, irreducibility of `E`, the cofinite membership hypothesis `hev` and
`E_{Ebad} ≠ 0`), take a topologically irreducible norm-preserving action `τ` of `G(F_∞)` by
bounded operators on a Hilbert space `K`, and a nonzero bounded `j : K → E` with
`j ∘ τ(g) = π(ofInfinite g) ∘ j`. Then there is a surjective linear isometry `K → M₀`
intertwining `τ` and `σ`.
The inclusion `M₀ → E` is a nonzero intertwiner from `σ`, so `span_boundedIntertwiners_eq_top`
(with `exists_ofInfinite_split`) makes the ranges of the bounded intertwiners from `σ` total in
`E`. `unitary_isotypy` then gives the equivalence.

## Rank-one data

`exists_rankOneData`: let `G` be affine over `F`, let the groups `G(F_p)` at the finite places
be locally compact and totally disconnected with their Borel measurable structures, let the
`U p` be compact open subgroups and `μp p` Haar measures. Let the `ρ p` be irreducible and
admissible, and let the `U p`-fixed vectors of `ρ p` form a line for every `p ∉ Ebad`. Then there are `ψ p`, `w p` at all finite
places such that:

* `ψ p (w p) = 1` and `ψ p ⊗ w p` is smooth of finite rank (`IsSmoothFiniteRank`), for every
  finite place `p`;
* `ψ p ⊗ w p` is the Hecke action of the normalized indicator of `U p` for `p ∉ Ebad`.

At `p ∈ Ebad`, use `exists_rankOne_of_ne_zero` with a nonzero vector. At `p ∉ Ebad`, take a
nonzero `U p`-fixed vector, use `exists_isRankOneAt`, and apply
`smulRight_eq_heckeAction_of_finrank_eq_one`.
