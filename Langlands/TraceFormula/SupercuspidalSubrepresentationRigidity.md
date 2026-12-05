# Two closed irreducible summands of the supercuspidal division class

The module `Langlands.TraceFormula.SupercuspidalSubrepresentationRigidity` proves
`eq_of_isSupercuspidalDivisionSummand` and three restatements used to apply it.

## Declarations

- `compactQuotientSummandExpansion_unfold`, `generalLinearCuspidalTestSpectralExpansion_unfold`,
  `rangeNormalizedTraceComparison_unfold`: extract the clauses used below from the conclusions of
  `exists_compactQuotientSummandExpansion`, of `GeneralLinearCuspidalTestSpectralExpansionStatement`
  and of `DivisionAlgebraCuspidalRangeNormalizedTraceComparisonStatement`, stated with the
  measurable-space instances of this module, which fixes the elaborated form in which they are
  used. The compact quotient helper drops the conjunct `Function.Injective P` and keeps the
  completeness of the summands, their irreducibility, the Hilbert sum and the trace expansion;
  the other two keep all clauses of their source.
- `eq_of_isSupercuspidalDivisionSummand`: in the setting of `eq_of_supercuspidal_summand`, let
  `T`, `T'` be closed irreducible subrepresentations of the canonical quotient `L²` of the unit
  group of `A` (`IsClosedIrreducible`) in the class `IsSupercuspidalDivisionSummand A r p₁`, with
  a common irreducible finite constituent at every finite place outside a finite set `bad`. Then
  `T = T'`.

## Proof of `eq_of_isSupercuspidalDivisionSummand`

1. `T` projects injectively onto some member `P₁ i₀` of the Hilbert sum
   (`exists_summand_starProjection_injective`).
2. Let `X` be a subrepresentation of the class with the finite constituents of `T` outside `bad`,
   and `P₁ i` a member onto which `X` projects injectively. Its component at `p₁` is a finite
   constituent of `X` (`exists_equiv_of_isFiniteConstituent`), hence equivalent to the
   representation `τ` of the class; through the chart, `τ` is a Jacquet–Langlands partner of the
   supercuspidal `ρ` (`isJacquetLanglandsPair_of_isDivisionLocalTransfer`). The central
   elements act on the finite constituent by scalars of absolute value one
   (`norm_eq_one_of_isFiniteConstituent`), so `ρ` is square-integrable
   (`IsJacquetLanglandsPair.isSquareIntegrable_of_norm_scalar`). Outside `bad` the components of
   `P₁ i` and `P₁ i₀` are both equivalent to the common constituent. Hence `i = i₀` by
   `eq_of_supercuspidal_summand`.
3. For such an `X`, the projections of `X` onto all members other than `P₁ i₀` vanish
   (`starProjection_injective_of_ne_zero` and step 2), so `X ≤ P₁ i₀`
   (`le_of_starProjection_eq_zero`), and `X = P₁ i₀` by the irreducibility of `P₁ i₀`.
4. Steps 2–3 apply to `X = T` and to `X = T'`, so `T = P₁ i₀ = T'`.
