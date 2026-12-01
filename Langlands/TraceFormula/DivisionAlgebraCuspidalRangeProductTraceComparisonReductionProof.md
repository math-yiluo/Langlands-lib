# Proof of the trace comparison for restricted products with a cuspidal factor, from its two inputs

`Langlands.TraceFormula.divisionAlgebraCuspidalRangeProductTraceComparisonReduction` proves
`DivisionAlgebraCuspidalRangeProductTraceComparisonReductionStatement`, the implication

`DivisionAlgebraCuspidalSimpleTraceComparisonStatement →
 DivisionAlgebraRestrictedTestRegularityStatement →
 DivisionAlgebraCuspidalRangeProductTraceComparisonStatement`.

The proof is the theorem
`divisionAlgebraCuspidalRangeProductTraceComparison_of_prerequisites` of the module
`Langlands.TraceFormula.DivisionAlgebraCuspidalRangeProductTraceComparisonReduction`, whose
type is the unfolded statement. Its paired Markdown describes the argument; in outline:

1. The algebra is a division ring because it embeds in the division algebra at the first
   division place, and `nonempty_divisionAlgebraAwayCharts` provides matrix charts at the
   split places, an exceptional finite set and a uniformly integral family of compact open
   subgroups, from the hypotheses that the algebra splits at the finite places other than
   `p₁`, `p₂` and at infinity.
2. The split restricted product is a single tensor and an adelic test function. The
   regularity premise, applied to the family of subgroups of the charts, together with the
   local constancy of the charted local factors, shows that the division restricted product
   is an adelic test function.
3. The simple trace comparison is applied to the split test and to `k · f'`, where `k > 0`
   is the constant of `exists_productOrbitalScale`, which compares the orbital integrals of
   the canonical averages at corresponding rational points. The vanishing constant terms at
   `p₁` give the unipotent vanishing; the regular elliptic support at `p₂` gives the
   elliptic support and the vanishing at rational points with inseparable reduced
   characteristic polynomial; and a regular elliptic rational point whose characteristic
   polynomial does not occur in the algebra fails to be elliptic at `p₁` or at `p₂`, and at
   such a place the local orbital integrals vanish.
4. Linearity of the canonical integrated action gives `tr R'(f') = k⁻¹ · tr R(f)`, so the
   constant of the conclusion is `c = k⁻¹`. The image of `R(f)` is cuspidal by
   `canonicalIntegratedAction_mem_cuspidal_productTest`, from the vanishing constant terms at
   `p₁`.

## Sources

- Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples p-adiques*,
  1984, §B.1.a and §B.2.a (printed pp. 78 and 83).
- Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the Trace
  Formula*, 1989, Chapter 1, §4 (printed pp. 42–44), equations (4.4)–(4.6).
