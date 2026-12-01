# Haar volumes of product sets through the canonical norm-one decomposition

Let `H` be a connected reductive group scheme over a number field `F`, with adelic points
`H(𝔸)`, norm-one subgroup `H(𝔸)¹` (`normOneSubgroup`), canonical split central component
`i : T → H` with positive point map `P` (`positivePointMap`) and normalized positive Haar
measure `ρ` (`normalizedPositiveHaarMeasure`, equal to `intrinsicPositiveHaarMeasure` by
`intrinsicPositiveHaarMeasure_eq`). For a function `h : H(𝔸) → [0, ∞]`, the lower Lebesgue
canonical average `canonicalNormOneLintegralAverage F H hH h` is `x ↦ ∫⁻ h(P(a) x) dρ(a)` on
`H(𝔸)¹`.

Haar conventions. The Haar measures `haar_{H(𝔸)}` of the ambient group and `haar_{H(𝔸)¹}` of
the norm-one subgroup are Mathlib's `Measure.haar`. The measure `ρ` is not Mathlib's Haar
measure of the positive subgroup: it is the Haar measure of the positive subgroup multiplied by
the positive scalar for which the image of `ρ × haar_{H(𝔸)¹}` under `(a, x) ↦ P(a) x` is
exactly `haar_{H(𝔸)}` (`normalizedPositiveHaarMeasure` and
`map_normalizedPositiveHaarMeasure_prod` in `Langlands.Global.AdelicSplitCenterHaar`). The
factor measures `m₁`, `m₂`, `μ_J` in `haar_twoFinitePlaceBox` are not required to be Haar
measures: that theorem takes arbitrary s-finite measures subject to the stated pushforward
equality onto `haar_{H(𝔸)¹}`.

This module contains only measure theory on the decomposition `H(𝔸) = P(T(𝔸)^+) × H(𝔸)¹`; it
is the computation behind the comparison of Haar volumes of boxes in the trace comparison
between `GL_n` and an inner form.

## Statements

`measurable_canonicalNormOneLintegralAverage`. If `h` is measurable, its lower Lebesgue
canonical average is measurable on `H(𝔸)¹`.

`lintegral_haar_eq_canonicalNormOneLintegralAverage`. If `h` is measurable, then

`∫⁻ h d(haar_{H(𝔸)}) = ∫⁻ (canonicalNormOneLintegralAverage h) d(haar_{H(𝔸)¹})`.

`canonicalNormOneLintegralAverage_charted`. Let `p₁ ≠ p₂` be finite places, `q` a canonical
norm-one projection (`CanonicalNormOneProjection`), and `c₁ : H(F_{p₁}) ≃ X₁`,
`c₂ : H(F_{p₂}) ≃ X₂` isomorphisms of topological groups. Write
`D = chartedNormOneDecomposition q hne c₁ c₂ : (X₁ × X₂) × J → H(𝔸)¹`, where `J` is the
norm-one away group `normOneAwayTwoFinitePlaces F H p₁ p₂`. Let `f₁ : X₁ → [0, ∞]`,
`f₂ : X₂ → [0, ∞]`, and let `fw : H(𝔸) → [0, ∞]` be invariant under right multiplication by
the points at `p₁` and at `p₂` (`finitePlacePointInclusion`). Then for every
`x = ((x₁, x₂), j)` with `f₁(x₁) f₂(x₂) ≠ ∞`, the average of
`z ↦ f₁(c₁ z_{p₁}) · f₂(c₂ z_{p₂}) · fw(z)` at `D x` equals

`f₁(x₁) · f₂(x₂) · canonicalNormOneLintegralAverage fw j`.

`haar_twoFinitePlaceBox`. In the same setting, let `m₁`, `m₂`, `μ_J` be s-finite measures on
`X₁`, `X₂`, `J` whose product is carried by `D` to the Haar measure of `H(𝔸)¹`:
`map D ((m₁ × m₂) × μ_J) = haar_{H(𝔸)¹}`. Assume `X₁`, `X₂` carry Borel σ-algebras and `X₂`
is second countable. Let `V₁ ⊆ X₁`, `V₂ ⊆ X₂` be measurable and let `B ⊆ H(𝔸)` be a measurable
set invariant under right multiplication by the points at `p₁` and at `p₂`. Then

`haar_{H(𝔸)} {y : c₁(y_{p₁}) ∈ V₁, c₂(y_{p₂}) ∈ V₂, y ∈ B} =
  m₁(V₁) · m₂(V₂) · ∫⁻ canonicalNormOneLintegralAverage (1_B)(j) dμ_J(j)`.

## Proofs

Measurability and the integral formula. The decomposition `normOneDecomposition` is a
homeomorphism `T(𝔸)^+ × H(𝔸)¹ → H(𝔸)`, `(a, x) ↦ P(a) x`, and the Haar measure of `H(𝔸)` is
the image of `ρ × haar_{H(𝔸)¹}` (`map_normalizedPositiveHaarMeasure_prod`). The function
`(a, x) ↦ h(P(a) x)` is measurable, so its partial lower integral in `a` is measurable
(`Measurable.lintegral_prod_left'`), and Tonelli's theorem (`lintegral_prod_symm'`) after the
change of variables `lintegral_map_equiv` gives the formula.

The charted average. With `x' = ((c₁⁻¹ x₁, c₂⁻¹ x₂), j)` one has `D x = D₀ x'` for the
uncharted decomposition `D₀ = normOneTwoFinitePlaceDecomposition`, and
`D₀ x' = q(d) · j` with `d` the point of `H(𝔸)` with components `c₁⁻¹ x₁` at `p₁`,
`c₂⁻¹ x₂` at `p₂` and `1` elsewhere (`twoFinitePlaceInclusion`). Since
`q(q(d) d⁻¹) = 1`, the element `q(d) d⁻¹` lies in the kernel of `q`, which is the canonical
positive subgroup (`CanonicalNormOneProjection.ker_eq`, `canonicalSubgroup_eq_imageSubgroup`);
so `q(d) = P(b) d` for some positive point `b`. As `d` commutes with `j`
(`twoFinitePlaceInclusion_commute`), `P(a) · D x = P(a b) · j · d`. The positive points are
trivial at finite places (`atPlace_positivePointMap_mul`), so the components of `P(a) · D x`
at `p₁` and `p₂` are those of `D x`, namely `c₁⁻¹ x₁` and `c₂⁻¹ x₂` (the two-place
projection inverts `D₀`). By the invariance of `fw`, the integrand at `a` is
`f₁(x₁) f₂(x₂) fw(P(a b) j)`. The constant factor leaves the integral because it is finite
(`lintegral_const_mul'`), and `b` is removed by the right invariance of `ρ`
(`lintegral_mul_right_eq_self`).

The box volume. The indicator of the box factors as
`1_{V₁}(c₁ z_{p₁}) · 1_{V₂}(c₂ z_{p₂}) · 1_B(z)`, and `1_B` is invariant at `p₁` and `p₂`.
Write the volume as the lower integral of the indicator, apply the integral formula, pull the
Haar measure of `H(𝔸)¹` back along `D` by the hypothesis on `m₁`, `m₂`, `μ_J`, and evaluate
the charted average pointwise; the factor `1_{V₁}(x₁) 1_{V₂}(x₂)` takes only the values `0`
and `1`, so it is finite. Tonelli's theorem for products of functions of separate variables
(`lintegral_prod_mul`, twice) and `lintegral_indicator_one` give
`m₁(V₁) · m₂(V₂) · ∫⁻ canonicalNormOneLintegralAverage (1_B)(j) dμ_J(j)`. The norm-one away
group is second countable as a subspace of `H(𝔸)`; this and the second countability of `X₂`
make the Borel σ-algebras of the products the product σ-algebras.
