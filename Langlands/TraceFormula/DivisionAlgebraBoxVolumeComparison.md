# Haar volumes of corresponding product sets for `GL_n` and a division algebra

Let `F` be a number field, `A` a central division algebra over `F`, `D = Aˣ` its unit group
scheme (`FiniteAlgebraUnits.groupScheme`), `G = GL_n` over `F`, and `p₁ ≠ p₂` finite places.
For a group scheme `H` over `F`, `H(𝔸)` denotes its adelic points, `H(𝔸)¹` the norm-one
subgroup, `J_H` the norm-one away group `normOneAwayTwoFinitePlaces F H p₁ p₂`, and
`canonicalNormOneLintegralAverage F H hH h` the lower Lebesgue canonical average
`x ↦ ∫⁻ h(P(a) x) dρ(a)` of `h : H(𝔸) → [0, ∞]` on `H(𝔸)¹` (module
`PositiveAverageAwayComparison`). All Haar measures of adelic groups are Mathlib's
`Measure.haar`.

This module computes the Haar volume of a set of adelic points of `G`, respectively `D`, given
by a condition on the infinite component, conditions at `p₁` and `p₂`, and integrality
conditions at all other finite places, and compares the two volumes. The comparison constant
is `c₂ / κ`, where `κ` compares Haar measures of the norm-one away groups and `c₂` compares the
canonical averages; these are the two scales whose quotient `k = κ / c₂` is the constant of
`exists_productOrbitalScale`. The volume identity is the one required of the trace constant
`c = k⁻¹` in `DivisionAlgebraCuspidalProductTraceComparisonStatement`.

## Definitions

`awayBox p₁ p₂ W K`, for a group scheme `H`, a set `W` of infinite adelic points and sets
`K p ⊆ H(F_p)` for the finite places `p`, is the set of `y ∈ H(𝔸)` with infinite component in
`W` and `y_p ∈ K p` for every finite place `p ≠ p₁, p₂`.

`DivisionAlgebraAwayCharts.infiniteMatrixPoint C`, for split charts
`C : DivisionAlgebraAwayCharts A n p₁ p₂`, sends an infinite adelic point `z` of `D` to the
infinite adelic point of `G` whose matrix (through `GeneralLinearGroupPoints.infiniteEquiv`) is
the image of `z` under `finiteAlgebraInfiniteUnitEquiv` followed by the units map of
`C.infinite`.

## Statements

General facts for a group scheme `H` with affine underlying scheme:

- `infinite_eq_of_atPlace_inl`: two adelic points with the same components at all
  archimedean places have the same infinite component.
- `infinite_mul_finitePlacePointInclusion`: right multiplication by the image of a point at a
  finite place (`finitePlacePointInclusion`) does not change the infinite component.
- `infinite_awayTwoFinitePlaceProjection`: the projection `awayTwoFinitePlaceProjection` to
  the away group does not change the infinite component.
- `measurableSet_awayBox`: if `W` is measurable and `K p` is closed for every `p ≠ p₁, p₂`,
  then `awayBox p₁ p₂ W K` is measurable.
- `mul_finitePlacePointInclusion_mem_awayBox_iff`: for `v = p₁` or `v = p₂`, the point
  `z · ι_v(y)` lies in the away box if and only if `z` does.
- `awayTwoFinitePlaceProjection_mem_awayBox_iff`: a point lies in the away box if and only if
  its projection to the away group does.

Below, `m₁`, `m₂` are Haar measures on `GL_n(F_{p₁})`, `GL_n(F_{p₂})`, and `m'₁`, `m'₂` Haar
measures on `Δ₁ˣ`, `Δ₂ˣ`, where `t_j : F_{p_j} ⊗ A ≃ Δ_j` are isomorphisms onto central division
algebras `Δ_j` over `F_{p_j}`. Let `μ_J`, `μ'_J` be Haar measures on `J_G`, `J_D`.

`haar_matrixBox`. If the charted decomposition
`chartedNormOneDecomposition (canonicalNormOneProjection F G hG) hne (finiteMatrixChart p₁)
(finiteMatrixChart p₂)` carries `(m₁ × m₂) × μ_J` to the Haar measure of `G(𝔸)¹`, then for
measurable `W`, `V₁`, `V₂`, the set `B_G` of `y ∈ G(𝔸)` with infinite component in `W`,
`y_{p₁} ∈ V₁`, `y_{p₂} ∈ V₂` (through `localGLEquiv`) and `y_p ∈ GL_n(O_p)`
(`glIntegralSubgroup`) for all other finite places `p` has volume

`haar_{G(𝔸)}(B_G) = m₁(V₁) · m₂(V₂) · ∫⁻ canonicalNormOneLintegralAverage (1_{B^a}) dμ_J`,

where `B^a = awayBox p₁ p₂ W (GL_n(O_p))_p`.

`haar_divisionBox`. If the charted decomposition of `D(𝔸)¹` through the charts
`placeChart A p₁ t₁`, `placeChart A p₂ t₂` carries `(m'₁ × m'₂) × μ'_J` to the Haar measure of
`D(𝔸)¹`, then for every map `e` from the infinite adelic points of `D` to those of `G`, every
family of subgroups `K' p ⊆ D(F_p)` such that `B'^a = awayBox p₁ p₂ (e⁻¹ W) K'` is measurable,
and measurable `V'₁`, `V'₂`, the set `B_D` of `y ∈ D(𝔸)` with `e(y_∞) ∈ W`,
`t₁(y_{p₁}) ∈ V'₁`, `t₂(y_{p₂}) ∈ V'₂` and `y_p ∈ K' p` for all other finite places has volume

`haar_{D(𝔸)}(B_D) = m'₁(V'₁) · m'₂(V'₂) · ∫⁻ canonicalNormOneLintegralAverage (1_{B'^a}) dμ'_J`.

For split charts `C` the following hold.

- `DivisionAlgebraAwayCharts.infiniteMatrixPoint_infinite`: on the away group of `D`, the
  charted infinite component equals the infinite component of the image under the away
  isomorphism `C.awayHomeomorph`.

The remaining statements assume that the levels of `C` at the finite places `p ≠ p₁, p₂` are
the preimages of `GL_n(O_p)` under `finiteSplitPointEquiv A n p (C.finite p _ _)` (hypothesis
`hlev`, satisfied by the charts `DivisionAlgebraAwayCharts.twoPlace C` by
`mem_integralLevels_iff`).

- `DivisionAlgebraAwayCharts.mem_awayBox_awayHomeomorph_iff`: a point `x` of the away group
  of `D` lies in `awayBox p₁ p₂ (infiniteMatrixPoint⁻¹ W) (C.levels)` if and only if
  `C.awayHomeomorph x` lies in `awayBox p₁ p₂ W (GL_n(O_p))_p`.
- `DivisionAlgebraAwayCharts.measurableSet_divisionAwayBox`: for measurable `W`, the division
  away box `awayBox p₁ p₂ (infiniteMatrixPoint⁻¹ W) (C.levels)` is measurable.
- `DivisionAlgebraAwayCharts.lintegral_divisionAwayBox_eq`: let `Φ : J_D ≃ J_G` be the
  norm-one away isomorphism `C.normOneAwayHomeomorph`. Assume `map Φ⁻¹ μ_J = κ · μ'_J` with
  `κ ≠ 0`, and that for all `h_D : D(𝔸) → [0, ∞]`, `h_G : G(𝔸) → [0, ∞]` with
  `h_D(y) = h_G(C.awayHomeomorph y)` on the away group of `D`, the lower Lebesgue canonical
  averages satisfy `W_{h_D}(a) = c₂ · W_{h_G}(Φ a)` on `J_D`. Then

  `∫⁻ W_{1_{B'^a}} dμ'_J = (c₂ / κ) · ∫⁻ W_{1_{B^a}} dμ_J`.

- `DivisionAlgebraAwayCharts.haar_box_eq_of_scales`: under the hypotheses of
  `haar_matrixBox`, `haar_divisionBox` and `lintegral_divisionAwayBox_eq` (the hypotheses on
  `μ_J`, `μ'_J`, `κ`, `c₂` are exactly the conjuncts provided by `exists_productOrbitalScale`
  for the charts `C`), for measurable `W`, `V₁`, `V₂`, `V'₁`, `V'₂`,

  `(κ / c₂)⁻¹ · haar_{G(𝔸)}(B_G) · m'₁(V'₁) · m'₂(V'₂) =
    haar_{D(𝔸)}(B_D) · m₁(V₁) · m₂(V₂)`,

  where `B_D` has infinite condition `infiniteMatrixPoint(y_∞) ∈ W`, conditions through `t₁`,
  `t₂` at `p₁`, `p₂` and `y_p ∈ C.levels p` elsewhere. The factor `(κ / c₂)⁻¹` is written
  `ENNReal.ofReal (((κ / c₂ : ℝ≥0) : ℝ)⁻¹)`, the form of the volume conjunct of
  `DivisionAlgebraCuspidalProductTraceComparisonStatement` for the constant
  `c = ((κ / c₂ : ℝ≥0) : ℝ)⁻¹`. No finiteness of the volumes is needed.

## Proofs

The infinite component is determined by the archimedean components
(`InfiniteAdelicGroupPoints.completions` is injective). The points `ι_p(y)` and the projection
to the away group change only the components at finite places
(`atPlace_finitePlacePointInclusion_of_ne`, `atPlace_awayTwoFinitePlaceProjection_of_ne`), which
gives the three facts on infinite components and the two invariance properties of away boxes.
For the invariance under right multiplication by `ι_v(y)` with `v ∈ {p₁, p₂}`, every omitted
finite place `p` differs from `v`, and the Library's `atPlace_mul_finitePlacePointInclusion_of_ne`
(module `NormOneThreePlaceOrbital`) gives `(z · ι_v(y))_p = z_p`.
An away box is the intersection of the preimage of `W` under the continuous infinite component
with the closed set `⋂_{p ≠ p₁, p₂} {y : y_p ∈ K p}`.

`haar_matrixBox` and `haar_divisionBox`. Reordering the conditions writes `B_G` as
`{y : c₁(y_{p₁}) ∈ V₁, c₂(y_{p₂}) ∈ V₂, y ∈ B^a}` (the chart `finiteMatrixChart` is
`localGLEquiv` as a map, and `placeChart A p t` is `finiteAlgebraPlaceUnitEquiv` followed by
the units map of `t`), and similarly for `B_D`. The away boxes are measurable and invariant at
`p₁` and `p₂`, so `haar_twoFinitePlaceBox` (module `CanonicalNormOneLintegralBox`) applies. The
local groups and the norm-one away groups are locally compact and second countable (the units
of `Δ_j` by `DivisionWeylTorus.units_secondCountableTopology`, module
`Langlands.JacquetLanglands.DivisionWeylMeasure`; the away
groups as closed subgroups, kernels of `normOneTwoFinitePlaceProjection`), so the Haar
measures involved are σ-finite.

The membership criterion compares the infinite components through
`infiniteMatrixPoint_infinite` (which is `infinite_awayHomeomorph`) and the components at
`p ≠ p₁, p₂` through `hlev` and `C.atPlace_awayHomeomorph_finite`. The division away box is
the preimage of the matrix away box under the continuous map
`y ↦ C.awayHomeomorph (awayTwoFinitePlaceProjection y)`, by the membership criterion and
`awayTwoFinitePlaceProjection_mem_awayBox_iff`, hence measurable.

`lintegral_divisionAwayBox_eq`. By the membership criterion, the indicators
`h_D = 1_{B'^a}` and `h_G = 1_{B^a}` correspond under the away isomorphism, so
`W_{1_{B'^a}}(a) = c₂ · W_{1_{B^a}}(Φ a)` for all `a ∈ J_D`. Integrating against `μ'_J` gives
`∫⁻ W_{1_{B'^a}} dμ'_J = c₂ · ∫⁻ W_{1_{B^a}} ∘ Φ dμ'_J`. On the other hand, by the change of
variables along the measurable equivalence `Φ⁻¹` (`lintegral_map_equiv`) and
`map Φ⁻¹ μ_J = κ μ'_J`, `κ · ∫⁻ W_{1_{B^a}} ∘ Φ dμ'_J = ∫⁻ W_{1_{B^a}} dμ_J`. Multiplying the
claimed identity by the finite nonzero number `κ` reduces it to these two equalities and
`κ · (c₂ / κ) = c₂`.

`haar_box_eq_of_scales`. Write `X = ∫⁻ W_{1_{B^a}} dμ_J`. By `haar_matrixBox`,
`haar(B_G) = m₁(V₁) m₂(V₂) X`. By `haar_divisionBox` with `e = infiniteMatrixPoint` and
`K' p = C.levels p` (measurable by `measurableSet_divisionAwayBox`), together with
`lintegral_divisionAwayBox_eq`, `haar(B_D) = m'₁(V'₁) m'₂(V'₂) (c₂ / κ) X`. Since
`ofReal(((κ / c₂ : ℝ≥0) : ℝ)⁻¹) = c₂ / κ` in `[0, ∞]`, both sides of the claim equal
`(c₂ / κ) · m₁(V₁) m₂(V₂) m'₁(V'₁) m'₂(V'₂) · X`, by commutativity of multiplication in
`[0, ∞]`.
