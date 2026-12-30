# Outside sums of principal series traces over the rationals

This is the upper Borel case for \(\mathrm{SL}_2/\mathbb Q\) of the
outside coefficient calculation associated with Arthur, *A stable
trace formula I. General expansions*, §3, (3.7)–(3.10) and Lemma 3.2.
The sum uses the given `DiscreteComponent` of the split torus, an
ordinary adelic test \(a\) on the ambient group with maximal compact at
infinity, and an additive Haar measure on the relative parameter space
`axis ⊓ Lᗮ`. It concerns the outside weights paired with induced traces.

For \(p=(t,\pi)\) with \(\pi\) in the support at radius \(t\), the
corresponding Hecke character \(\chi_\pi\) is unitary by
`discreteCharacter_unitary`. In the namespace
`Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual.Upper`,
`principalTerm` evaluates
\[
 a_{\rm disc}(\pi)\,r(t,\pi,x)\,
   \operatorname{tr}\bigl(\operatorname{principalOp}(\chi_\pi,x,a)\bigr).
\]
The operator acts on the Hilbert space of the normalized principal
series. Its trace class property is `principalOp_trace`.

`ordinaryDescent` uses `smooth_torusTest` and `rational_ordinary` to
view the torus constant term as an ordinary test. Substitution of
`principalOp_character` and `torusTest_eq` gives `principalTerm_eq`,
the pointwise identification with `totalTerm` on this descended test.

By `totalPairing_hasSum`, the integral sum over pairs can be grouped
by radius (`principalTerm_hasSum`). For the outside weight `radiusWeight`
and for each correction `changeWeight` when \(V\subseteq T\), the
integrability and absolute convergence theorems of `OutsideSplitTotal`
then give integrability term by term, summability of the integrals of
norms, integrability of the sum and interchange of sum and integral.
Finally `principalTerm_split` transports `totalPairing_split` to obtain
the finite sum over pairs of Levi spaces for the change of places.
