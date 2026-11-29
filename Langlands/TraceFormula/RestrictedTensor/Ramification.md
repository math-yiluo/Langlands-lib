# Finitely many places with more than one fixed line

Work in the setting of the module `LocalOperator`: an action `π` of a group `A` by isometries
on a complex Hilbert space `E`, a homomorphism `ι` into `A` from a second countable locally
profinite group `Gv` (Hausdorff, locally compact, totally disconnected) with a Haar measure
and continuous orbit maps `y ↦ π (ι y) x`, an irreducible admissible representation `ρ` of `Gv` on `V` whose
occurrences separate operators (`OccurrencesSeparate`), and the local operators `Y y`
(`localOperator`) of the Hecke endomorphisms `y` of `V`. Fix a compact open subgroup `K` of
`Gv`.

`smulRight_mul_smulRight` records the product rule `(φ₁ ⊗ w₁)(φ₂ ⊗ w₂) = φ₁(w₂) · (φ₂ ⊗ w₁)` for
the rank-one maps `φ ⊗ w : v ↦ φ(v) w` (`LinearMap.smulRight`).

`IsRankOneAt ρ K φ w`: `w ∈ V^K` and `φ ∘ ρ(k) = φ` for `k ∈ K`. Such a `φ ⊗ w` is smooth of
finite rank, hence a Hecke endomorphism (`IsRankOneAt.isHecke`, from
`isHeckeOperator_of_isSmoothFiniteRank`).

## Halving at one place

`exists_halving`. Assume `dim V^K ≥ 2`, and let `W ≠ 0` be a finite-dimensional subspace of `E`
fixed pointwise by `Y(e_K)`, where `e_K` is the Hecke action of the normalized indicator of `K`,
and mapped into itself by `Y(φ ⊗ w)` whenever `IsRankOneAt ρ K φ w`. Then there is such a
`φ ⊗ w` with `φ(w) = 1`, `Y(φ ⊗ w)(W) ≠ 0` and `2 · dim Y(φ ⊗ w)(W) ≤ dim W`. Here
`Y(φ ⊗ w)(W)` is the image of the subspace `W`, which can be smaller than the range of
`Y(φ ⊗ w)` on `E`.

Proof. Let `b` be a basis of `V^K` (finite-dimensional by admissibility), `u = b₀`,
`u' = b₁`, and let `ψ`, `ψ'` be the coordinate functionals of `b₀`, `b₁` composed with the
projection `pr : V → V^K` given by `e_K`. These functionals are right `K`-invariant
(`Hecke.Homomorphism.heckeAction_normalizedIndicator_translate`, which needs `Gv` to be
nonarchimedean; this follows from local profiniteness by
`nonarchimedeanGroup_of_locallyProfinite`). Put `a = ψ ⊗ u`, `b = ψ' ⊗ u'`, `t = ψ ⊗ u'`,
`s = ψ' ⊗ u`. By the product rule and multiplicativity of `Y` (`localOperator_mul`):
`Y a Y b = 0`, `Y b Y t = Y t`, `Y s Y t = Y a`, `Y a² = Y a`, `Y b² = Y b`.

* `Y a (W) ≠ 0`. Otherwise every `K`-rank-one `φ ⊗ w` vanishes on `W`, because
  `φ ⊗ w = (ψ ⊗ w) · a · (φ ⊗ u)` and `Y(φ ⊗ u)` maps `W` into `W`. Writing
  `e_K = Σ_i (b_i^* ∘ pr) ⊗ b_i` (from `Module.Basis.sum_repr`) and using additivity of `Y`
  (`localOperator_sum`), `Y(e_K)` vanishes on `W`; since `Y(e_K)` is the identity on `W`, this
  forces `W = 0`.
* The dimension bound. `W_a = Y a(W)` and `W_b = Y b(W)` lie in `W`, and `W_a ⊓ W_b = 0`: a
  vector `x` of both satisfies `x = Y a x` (idempotence) and `Y a x = Y a Y b x₂ = 0`. The map
  `Y t` sends `W_a` into `W_b` (as `Y b Y t = Y t`) injectively, since `Y s Y t = Y a` is the
  identity on `W_a`. Hence `dim W_a ≤ dim W_b` and
  `2 dim W_a ≤ dim W_a + dim W_b = dim (W_a ⊔ W_b) ≤ dim W`.

## Several places

Now let `ι_p`, `ρ_p` be such data at the places `p` of a type `Pl`, with compact open
subgroups `K_p`. `IsRankOneStable q W` packages the two hypotheses of the halving step at `q`:
`W` is fixed pointwise by `Y_q(e_{K_q})` and mapped into itself by `Y_q(φ ⊗ w)` for every
`K_q`-rank-one `φ ⊗ w`. The three statements below assume that the operators of distinct
places commute: `π(ι_p g) π(ι_q h) = π(ι_q h) π(ι_p g)` for `p ≠ q`.

* `IsRankOneStable.map`: for `q ≠ q'`, if `W` is stable at `q'` then so is its image under a
  `K_q`-rank-one local operator at `q`, because local operators at distinct places commute
  (`localOperator_commute_of_ne`).
* `two_pow_card_le_finrank`: if `W ≠ 0` is finite-dimensional and stable at every place of a
  finite set `F` at each of which `dim V_q^{K_q} ≥ 2`, then `2^|F| ≤ dim W`. Induction on `F`:
  halve at the new place and apply the induction hypothesis to the image.
* `finite_of_finiteDimensional`: hence, for a finite-dimensional `W ≠ 0`, every set `R` of
  places at each of which `dim V_q^{K_q} ≥ 2` and `W` is stable is finite; otherwise `R` has a
  finite subset `F` with `|F| = dim W`, and `2^{dim W} ≤ dim W` is false
  (`Nat.lt_two_pow_self`).

## Eigenspaces of compact operators

`exists_eigenspace`: a nonzero compact symmetric operator `T` on a complex Hilbert space has an
eigenvalue `c ≠ 0` (`ContinuousLinearMap.eq_zero_of_forall_hasEigenvalue_eq_zero`), and its
eigenspace is nonzero and finite-dimensional (`ContinuousLinearMap.finite_dimensional_eigenspace`).
