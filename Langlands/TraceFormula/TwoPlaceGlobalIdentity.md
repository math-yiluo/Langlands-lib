# The identity of characters at the two ramified places from the global comparison

Module: `Langlands.TraceFormula.TwoPlaceGlobalIdentity`.

Setting: as in `Langlands.TraceFormula.TwoPlaceFibreIdentity`. The data are the cuspidal trace
comparison of the unit group `G'` of a central simple algebra `A` (a division algebra at the two
finite places `p₁ ≠ p₂`) with `GL_n`, the spectral expansions `P₁`, `P₂` of `L²([G'])` and
`L²([GL_n])`, the factorization data `D₁`, `D₂` of their summands, a finite set `T₀ ∋ p₁, p₂`,
and a base summand `i₀` of `L²([G'])` with lines of fixed vectors off `T₀`.

## Statements

* `twoPlaceDivisionFibre U' hU' ν₁ ν₂ s hU's D₁ sInf hp₁ hp₂ i₀`: the type of summands `i` of
  `L²([G'])` with lines of fixed vectors off `T₀` whose Hecke characters off `T₀`, pulled back by
  `twoPlacePullback`, agree with those of `i₀`, and whose archimedean component (transported by
  `divisionInfiniteChart`) is unitarily equivalent to that of `i₀`.
* `twoPlaceSplitFibre U' hU' ν₁ ν₂ s hU's D₁ D₂ sInf hp₁ hp₂ i₀`: the type of summands `j` of
  `L²([GL_n])` with lines of `GL_n(O_p)`-fixed vectors off `T₀` whose Hecke characters are those of
  `i₀` pulled back by `twoPlacePullback`, and whose archimedean component is unitarily equivalent to
  that of `i₀`.

  These are the two index sets of `twoPlaceFibreIdentity`.
* `sum_eq_of_tsum_eq`: for finite index types, an identity of `tsum`s is an identity of finite
  sums.
* `twoPlaceGlobalIdentity_fibre`: the fibre identity of `twoPlaceFibreIdentity`, for the test
  families `splitTestFamily` and `divisionTestFamily` of `TwoPlaceIsolation`, as an identity of
  finite sums over the two fibres (assumed finite).
* `twoPlaceGlobalIdentity`: let `u ∈ T₀`, `u ≠ p₁, p₂`. Let `floc₁`, `f'₁` and `floc₂`, `f'₂` be
  matching test functions on `GL_n(E_{p_j})` and `Δ_jˣ` (elliptic and regular supported), and `φ`
  a test function on `GL_n(E_u)` with vanishing constant terms. Assume the two fibres finite. Then

  `∑_{k} Θ_{p₁,k}(f'₁) · Θ_{p₂,k}(f'₂) · Θ_{u,k}(φ)
    = ∑_{k'} Θ_{p₁,k'}(floc₁) · Θ_{p₂,k'}(floc₂) · Θ_{u,k'}(φ)`.

  On the left, `k` runs over the division fibre; on the right, `k'` runs over the split fibre.
  Both sums are restricted to the members whose characters at the places of `T₀ \ {p₁, p₂, u}`
  and whose central character at `u` are those of `i₀`. On the `G'` side, the characters at
  `p_j` are evaluated at the pullbacks of `f'_j` along the charts
  `finiteAlgebraLocalChartContinuousEquiv`, for the measures `divisionLocalHaar`. The characters
  at `u` and at the places of `T₀ \ {p₁, p₂, u}` are taken in matrix coordinates. On the `GL_n`
  side, the characters are evaluated at the pullbacks along `splitLocalChart`, for the measures
  `splitLocalHaar`.

## Proof

*Fibre identity for the test families.* For tests `x p` at the places of
`T₀ \ {p₁, p₂, u}` and a scalar `z ∈ (E_u)ˣ`, let `fs₂` be the split test family and `fs₁` the
division test family built from it. On `GL_n(E_p)`, at `p₁`, `p₂`, the family `fs₂` reads `floc₁`,
`floc₂`; at `u` it reads the left translate `g ↦ φ(z⁻¹ g)` of `φ`. This translate still has
vanishing constant terms (`HasVanishingConstantTerms.comp_mul_left`). On `G'`, the family `fs₁`
is `f'_j` at `p_j` through the charts, and the pullback of `fs₂` through `s p` elsewhere. So
`twoPlaceFibreIdentity` applies. Its two `tsum`s are finite sums, which is
`twoPlaceGlobalIdentity_fibre`.

*Isolation.* `twoPlaceIsolation` with `K₁`, `K₂` the two fibres and `k₀` the member `i₀` of the
division fibre turns the identities for all `x`, `z` into the stated identity. The member `i₀`
belongs to the division fibre because its own Hecke characters and archimedean component trivially
agree (`unitarilyEquivalent_archimedeanTransport_refl`).
