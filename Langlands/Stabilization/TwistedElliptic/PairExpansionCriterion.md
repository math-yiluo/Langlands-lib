# Which rational elliptic classes contribute to the pair expansion?

`PairExpansionCriterionStatement` isolates the role of special prenorm
existence in passing from [prestabilization](Prestabilization.md) to
[the expansion over admissible pairs](PairExpansion.md). This is an
internal criterion derived from the indexing of the two sums in Labesse,
*Stable twisted trace formula: elliptic terms* (2004), V.2.1 and V.3.2.

For a twisted inner form \(D\), choose a set \(S\) of representatives of
stable conjugacy classes of rational elliptic points. Write
\[
  S_0=\{p\in S\mid \nexists q,\ D.\mathrm{SpecialPrenorm}(p,q)\}.
\]
The point \(q\) ranges over geometric points of the quasi-split chart.
Existence uses a common transporter for the point and the cochain, with
no quasi-split centralizer requirement. By
[`specialPrenorm_of_stablyConjugate`](SpecialPrenormComparisonProof.md)
this existence property is constant on each rational stable class.

`PairExpansion.OmittedBlocksVanish` asks for
\[
  \sum_{p\in S_0} \frac{M.\mathrm{characterSum}(N,\omega,f,p)}
                           {\widetilde\iota(p)}=0 .
\]
The sum uses `M.characterBlock`, including the fixed central average in
the Fourier terms. The assertion concerns the total and allows cancellation.
It quantifies over all number fields, connected reductive groups, twisted
inner forms with quasi-semisimple origin and `SplitRegular` twist, measures
\(M,N\), systems \(S\), characters trivial on rational points and test
functions as in the pair expansion. The sum over an empty \(S_0\) is zero.

The criterion assumes `SpecialPairsStatement`, `SpecialMeasureStatement`,
`SpecialComparisonStatement`, `PrestabilizationStatement` and
`SpecialFinitenessStatement`. Under these hypotheses it asserts that
`PairExpansionStatement` is equivalent to `PairExpansion.OmittedBlocksVanish`.
Prestabilization gives summability of the rational blocks. The comparison
in V.3.1 relates the nonzero special blocks to rational classes admitting
a special prenorm. Finiteness concerns **all** contributing special
classes, including those whose individual terms cancel, so the criterion
retains convergence over the individual pairs. It makes no assertion
that \(S_0\) is always empty or that the sum over it always vanishes.
