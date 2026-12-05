# The identity of characters at the two division places, with a cuspidal factor at the first

The module `Langlands.TraceFormula.RangeTwoPlaceGlobalIdentity` proves
`rangeTwoPlaceGlobalIdentity_fibre` and `rangeTwoPlaceGlobalIdentity`, the versions of
`twoPlaceGlobalIdentity_fibre` and `twoPlaceGlobalIdentity` (module
`Langlands.TraceFormula.TwoPlaceGlobalIdentity`) for the comparison clause of
`DivisionAlgebraCuspidalRangeNormalizedTraceComparisonStatement`.

## Statements

- `rangeTwoPlaceGlobalIdentity_fibre`: the identity of `rangeTwoPlaceFibreIdentity` for the test
  families `splitTestFamily` and `divisionTestFamily` (auxiliary place equal to `p₁`), as an
  identity of finite sums over the division fibre `twoPlaceDivisionFibre` and the split fibre
  `twoPlaceSplitFibre` of a base summand `i₀`, both assumed finite.
- `rangeTwoPlaceGlobalIdentity`: let `floc₁`, `f'₁` be matching tests at `p₁` with `floc₁` of
  vanishing constant terms, and `floc₂`, `f'₂` matching tests at `p₂`, elliptic and regular.
  With both fibres finite,

  `∑_k Θ_{p₁,k}(f'₁) · Θ_{p₂,k}(f'₂) = ∑_{k'} Θ_{p₁,k'}(floc₁) · Θ_{p₂,k'}(floc₂)`,

  where `k` runs over the division fibre and `k'` over the split fibre, both restricted to the
  members whose characters at the places of `T₀ \ {p₁, p₂}` are those of `i₀`. On the `G'` side
  the characters are taken at the pullbacks of `f'_j` along the charts
  `finiteAlgebraLocalChartContinuousEquiv`, on the `GL_n` side at the pullbacks of `floc_j` along
  `splitLocalChart`.

## Proof

`rangeTwoPlaceGlobalIdentity_fibre` evaluates the identity of `rangeTwoPlaceFibreIdentity` with
`sum_eq_of_tsum_eq`; `rangeTwoPlaceGlobalIdentity` feeds it to `rangeTwoPlaceIsolation` with the
base point `i₀` of the division fibre.
