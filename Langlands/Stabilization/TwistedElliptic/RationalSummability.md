# Rational summability and regrouping by stable classes

`Langlands.Stabilization.TwistedElliptic.RationalSummabilityStatement`
extracts the summability clause of
[`RationalExpansionStatement`](RationalExpansion.md). The theorem
`rationalBlocks_iff_summability` proves that this clause is equivalent to
[`RationalBlocksStatement`](RationalBlocks.md), the first regrouping in
the proof of J.-P. Labesse, *Stable twisted trace formula: elliptic terms*
(2004), Theorem V.2.1, p. 525. The equivalence is a consequence of the
Library formulations. Neither side is asserted unconditionally here.

## The summability clause

Let \(G\) be a connected reductive group over a number field \(F\),
with automorphism \(\theta\) satisfying `IsQuasiSemisimple θ 1` and
`SplitRegular θ`. For every `EllipticMeasures` family \(M\), system
\(\Gamma\) of rational elliptic representatives, continuous circle
character \(\omega\) trivial on the rational subgroup and smooth
compactly supported test \(f\), the statement asks for summability of
\[
  q\longmapsto T(q)=\texttt{M.term}\ \omega\ f\ q,\qquad q\in\Gamma .
\]
It makes no existence or independence assertion about \(M\) and
\(\Gamma\). The implication `rationalSummability_of_expansion` projects
the clause directly from the rational expansion statement.

There is a second sufficient condition. In
`rationalSummability_of_finiteness` assume
[`EllipticFinitenessStatement`](RationalExpansionInputs.md) and apply
it to the compact topological support of \(f\). Outside the resulting
finite set of representatives, \(f(zx^{-1}q\theta(x))=0\) for every
\(z\) in the positive fixed split centre and every adelic \(x\).
`RationalExpansion.orbital_eq_zero` gives a zero orbital value for the
fixed-centre average. Thus \(T\) has finite support. This uses the
support argument of `RationalExpansion.summable_term` with just the
finiteness hypothesis.

## The index identity

For `rationalBlocks_of_summability` fix also a system \(S\) of stable
elliptic representatives and a class map
\(r:\coprod_{p\in S}D_p\to\Gamma\) from the disjoint union of the
rational kernels. Write \(U(p,k)\) for `kernelTerm`.

Let \(z=(p,k)\) and \(q=r(z)\). By `IsClassMap.stable`, \(p\) and \(q\)
are stably conjugate. The last conjunct of
[`stableIndex`](StableIndexProof.md) gives
\(\widetilde\iota_G(p)=\widetilde\iota_G(q)\), and its fourth conjunct
gives \(\widetilde\iota_G(q)=\iota_G(q)\,j(q)\). This is
`RationalBlocks.tildeIota_eq`. With `stableTerm_eq_div` it gives the first
conjunct,
\[
  \frac{U(p,k)}{\widetilde\iota_G(p)}=\frac{T(q)}{j(q)} .
\]

## The full family

[`ellipticClasses`](EllipticClassesProof.md) provides a class map \(r'\) whose fibre over
each \(q\in\Gamma\) is in bijection with `IndexKernel` at \(q\).
`IsClassMap.unique` identifies \(r'\) with \(r\). Hence the fibre of \(r\)
over \(q\) has `Nat.card` equal to \(j(q)\) (`RationalBlocks.fiber_card`),
and \(j(q)>0\) by `stableIndex` (`RationalBlocks.j_pos`).

Given summability of \(T\) over \(\Gamma\), `hasSum_div_multiplicity`
with the multiplicity \(j\) gives
\[
  \sum_{z}\frac{T(r(z))}{j(r(z))}=\sum_{q\in\Gamma}T(q)
\]
as an unconditional sum over the disjoint union of the kernels. Rewriting
the summand by the index identity gives
`RationalBlocks.hasSum_stableTerm`, the second conjunct.

## Inner sums and blocks

For \(p\in S\), the restriction of a summable family on a sigma type to
one fibre is summable (`Summable.sigma_factor`). On the fibre over \(p\),
`stableTerm` is \(U(p,k)/\widetilde\iota_G(p)\) by definition
(`RationalBlocks.stableTerm_mk`). The index \(\widetilde\iota_G(p)\) is
positive by `stableIndex`, so `summable_div_const_iff` recovers
summability of \(k\mapsto U(p,k)\). This is
`RationalBlocks.summable_kernelTerm`, the third conjunct.

Dividing the sum of this inner family by \(\widetilde\iota_G(p)\) gives
`rationalBlock` at \(p\), which is `RationalBlocks.hasSum_block`.
`HasSum.sigma` then sums the family over the disjoint union fibre by fibre,
so `RationalBlocks.hasSum_rationalBlock` gives
\[
  \sum_{p\in S}\frac{\sum_{k\in D_p}U(p,k)}{\widetilde\iota_G(p)}
  =\sum_{q\in\Gamma}T(q),
\]
with the family of blocks summable. This is the fourth conjunct. By
definition `ellipticTrace` is \(J(L)\sum_{q\in\Gamma}T(q)\), which gives the
last conjunct.

## Recovering rational summability

Conversely, assume `RationalBlocksStatement`. For any given rational
system \(\Gamma\), `ellipticClasses` supplies a stable system \(S\)
and a class map \(r\). The first two conclusions of the regrouping give
summability of \(z\mapsto T(r(z))/j(r(z))\).
`summable_of_div_multiplicity` applies `HasSum.tsum_fiberwise` along
\(r\). Each fibre is finite because its `Nat.card` is positive. On
the fibre over \(q\) the summand is constant, with sum
\(j(q)\,(T(q)/j(q))=T(q)\). The resulting `HasSum` proves summability
of \(T\) over \(\Gamma\). This direction uses the summability implicit
in `HasSum` and needs no prior convergence of the rational series.
