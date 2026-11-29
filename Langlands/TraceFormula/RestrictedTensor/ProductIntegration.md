# Product integration of isometric actions

Let `π` be an action of a group `G` on a complex Banach space `E` by norm-preserving bounded
operators, let `μ` be a measure on `G`, and assume that the orbit maps `g ↦ π g x` are almost
everywhere strongly measurable.

## The integrated operator of an arbitrary weight

`integrate μ π f` is the integrated operator `x ↦ ∫ f(g) π(g) x dμ(g)`
(`Analysis.integratedIsometricAction`) when the weight `f : G → ℂ` is `μ`-integrable
(`integrate_eq`), and `0` otherwise (`integrate_of_not_integrable`). It is `0` for a weight
that vanishes almost everywhere (`integrate_eq_zero_of_ae_eq_zero`).

* `integrate_intertwine`: let `σ` be a second such action of `G`, on a Banach space `H`, and
  `D : H → E` a bounded operator with `D ∘ σ g = π g ∘ D` for all `g`. Then
  `integrate μ π f ∘ D = D ∘ integrate μ σ f` for every weight `f`: a bounded operator passes
  through the Bochner integral, and both sides vanish for a nonintegrable weight.
* `commute_integrate`: a bounded operator on `E` commuting with every `π g` commutes with
  `integrate μ π f` (the previous statement with `σ = π`).
* `integrate_congr_action`: `integrate` does not depend on the proofs of its hypotheses; equal
  actions give equal operators.

## Products

Let `G` and `D` be second countable topological groups with their Borel measurable structures
and σ-finite measures `μ` and `ν`, and let `π` be an action of `G × D` on `E` by
norm-preserving operators with continuous orbit maps. Write `σ` and `τ` for the restrictions
of `π` to the two factors.

`integrate_prod`: for all weights `f` on `G` and `b` on `D`,

`integrate (μ × ν) π (f ⊗ b) = integrate μ σ f ∘ integrate ν τ b`,

where `(f ⊗ b)(g, d) = f(g) · b(d)`. If `f` and `b` are integrable this is Fubini's theorem
(`integral_prod`), using `π (g, d) = π (g, 1) ∘ π (1, d)`. If one of them is not integrable,
the right side is `0`; then either the product weight is not integrable, and the left side is
`0` by definition, or it is integrable, in which case almost every slice in the direction of
the nonintegrable factor is integrable, which forces the other weight to vanish almost
everywhere, so the product weight vanishes almost everywhere.

`integrate_equiv`: let `e : D → G` be an isomorphism of topological groups, `η` a measure on
`D` with image `μ` under `e`, and `R` an action of `G` by norm-preserving operators with
continuous orbit maps. Then `integrate μ R f = integrate η (R ∘ e) (f ∘ e)` for every weight
`f` (change of variables along the measurable equivalence underlying `e`).

## Product Haar measures

`exists_productHaar`: let `G` and `D` be locally compact second countable topological groups
and `A` a topological group, all with their Borel measurable structures, and let
`e : G × D → A` be an isomorphism of topological groups. For Haar measures `μ` on `G` and `ν`
on `A` there is a Haar measure `η` on `D` such that `ν` is the image of `μ × η` under `e`.
Proof: the pullback of `ν` under `e` is a left-invariant measure on `G × D`, hence a scalar
multiple `c · (μ × η₀)` of the product with a fixed Haar measure `η₀` on `D`
(`Measure.isMulLeftInvariant_eq_smul`), with `c ≠ 0` because the pullback is nonzero; take
`η = c · η₀`.

These statements extend the one-place integration argument of the Library module
`Langlands.TraceFormula.IsotypicTrace.PlaceProduct` to arbitrary product factors and to weights
that need not be integrable.
