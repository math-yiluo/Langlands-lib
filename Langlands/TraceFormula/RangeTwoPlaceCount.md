# Counting the division summands of a supercuspidal type at the first division place

The module `Langlands.TraceFormula.RangeTwoPlaceCount` proves `rangeTwoPlaceCount` and the
helper `sum_subtype_eq_sum_filter_of_eq` (a sum over a subtype is the sum over the filter of the
predicate).

## Statement

In the setting of `rangeTwoPlaceGlobalIdentity` with `n = r + 1`, the division fibre of the base
summand `i₀` finite and the split fibre with at most one element, irreducible cuspidal split
summands (`hirr₂`, `hcusp₂`) and `GeneralLinearCanonicalCuspidalLocalGenericityStatement`, let
`ρ` be a square-integrable supercuspidal representation of `GL_n(E_{p₁})` with Jacquet–Langlands
partner `τ` on `Δ₁ˣ` (for the valuative relation `CompletionPadic.topologicalData`), and assume
that the component of `i₀` at `p₁`, transported to `Δ₁ˣ` by the chart, is equivalent to `τ`.
Assuming `SupercuspidalCoefficientDivisionMatchingTraceStatement` and
`JacquetLanglandsCharZeroStatement`:

- every member of the division fibre with the characters of `i₀` at the places of
  `T₀ \ {p₁, p₂}` and with component equivalent to `τ` at `p₁` is `i₀`;
- some member `j` of the split fibre with those characters has component equivalent to `ρ` at
  `p₁`, and a square-integrable component at `p₂` with a Jacquet–Langlands partner equivalent to
  the component of `i₀` at `p₂`.

## Proof

The identity of `rangeTwoPlaceGlobalIdentity` is transported to the local models: on the `G'`
side by `distribution_pullback_comp_symm` along `finiteAlgebraLocalChartContinuousEquiv`, using
`μ'_j = ν_j.map (chart_j)` and `divisionLocalHaar_left`, `divisionLocalHaar_right`; on the
`GL_n` side along `splitLocalChart`. The components at `p₂` of the split summands are generic
(`SummandFactorization.isGeneric_local`) with unitary central characters
(`SummandFactorization.nonempty_unitaryCentralCharacter_local`). The resulting local identity is
the hypothesis of `rangeTwoPlaceLocalCount`, whose conclusions are those of the theorem.

## Source

Deligne–Kazhdan–Vignéras (1984), Section B.1.b–f, printed pp. 78–81.
