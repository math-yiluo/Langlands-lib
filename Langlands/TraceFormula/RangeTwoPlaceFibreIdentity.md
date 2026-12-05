# The fibre identity of the comparison with a cuspidal factor at a division place

The module `Langlands.TraceFormula.RangeTwoPlaceFibreIdentity` proves
`rangeTwoPlaceFibreIdentity`, the version of `twoPlaceFibreIdentity`
(module `Langlands.TraceFormula.TwoPlaceFibreIdentity`) for the comparison clause of
`DivisionAlgebraCuspidalRangeNormalizedTraceComparisonStatement`.

## Statement

Setting and notation are those of `twoPlaceFibreIdentity`: the subgroups and Haar measures of
`Langlands.TraceFormula.TwoPlaceGlobalChoices`, the box clause `hbox` and the comparison clause
`hGT` (here the range comparison, with `ParabolicDynamicStatement` for the cuspidal subspace), the
expansions `P₂`, `P₁` with factorization data `D₂`, `D₁`, and a base summand `i₀` of `L²([G'])`
with lines of fixed vectors off a finite set `T₀ ∋ p₁, p₂`. For test functions at the places of
`T₀` with vanishing constant terms at `p₁` matching `f'₁`, elliptic support at `p₂` matching the
regularly supported `f'₂`, and arbitrary tests at the other places of `T₀`,

`∑' i, ∏_{p ∈ T₀} Θ_{(D₁ i).ρ p}(fs₁ p) = ∑' j, ∏_{p ∈ T₀} Θ_{(D₂ j).ρ p}(fs₂ p)`,

where `i` and `j` run over the summands with lines of fixed vectors off `T₀`, the Hecke
characters of `i₀` off `T₀` (through `twoPlacePullback`) and the archimedean component of `i₀`.
There is no auxiliary place.

## Proof

As for `twoPlaceFibreIdentity`: the trace identity at Hecke tests is
`rangeCuspidalHeckeTestComparison`; the Hecke characters off `T₀` and the archimedean
components are isolated by `tsum_heckeArchimedeanFibre_eq`, whose constants are the factorization
constants of the summands (equal for all summands of `L²([G'])`, `SummandFactorization.c_eq`)
and, on the `GL_n` side, are related to them by the box clause
(`constant_mul_eq_of_twoPlaceChoices`).
