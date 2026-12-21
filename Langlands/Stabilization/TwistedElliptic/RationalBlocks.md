# Regrouping the rational elliptic trace

This is the first part of the proof of Labesse (2004), Theorem V.2.1,
p. 525. Let \(S\) and \(\Gamma\) represent stable and rational elliptic
classes, respectively. For \(p\in S\), put
\(D_p=\ker[H^1(F,I_p)\to H^1(F,G)]\), a pointed set. The class map
\(r:\coprod_{p\in S}D_p\to\Gamma\) of `EllipticClasses` selects a
rational representative \(q=r(p,k)\).

`kernelTerm` uses that representative to form
\[
  U(p,k)=\tau(I_q)\,O_{q,\omega}(f^0).
\]
The function `stableTerm` divides this by \(\widetilde\iota_G(p)\).
`rationalBlock` sums \(U(p,k)\) over \(k\) and then divides by that
same index. Corollary III.1.3 gives the index identity
\(\widetilde\iota_G(p)=\widetilde\iota_G(q)=\iota_G(q)j(q)\).
Thus each rational term occurs with weight \(1/j(q)\) at each point
of its fibre, of cardinality \(j(q)\).

`RationalBlocksStatement` asks for this termwise equality and for the
sum of `stableTerm` over the full disjoint union to be the sum of the
rational terms. It also asks for summability of the inner kernel
families and of the family of blocks, with
\[
  T_e(f,\omega)=J(L)\sum_{p\in S}
       \frac{\sum_{k\in D_p} U(p,k)}{\widetilde\iota_G(p)} .
\]
The hypotheses on the origin, split action, character and test are
those of `RationalExpansionStatement`.

## Summation and class map lemmas

`hasSum_div_multiplicity` proves the general summation step. It
partitions the family of norms into finite nonempty fibres. Each
fibre sum cancels the positive cardinality in the denominator, giving
the norm of the original term. The criterion for summability over a
partition gives absolute convergence, so one can sum the complex
family along the same fibres and use the same cancellation. No
uniform bound on the cardinalities is needed.

`IsClassMap.stable` takes the cocycle witnessing `HasInvariant` and
uses its values to witness membership of each Galois discrepancy in
the geometric stabilizer. `IsClassMap.unique` identifies two maps
pointwise from the defining equivalence. `stableTerm_eq_div` rewrites
the denominator using the index identity and rearranges the divisions.
