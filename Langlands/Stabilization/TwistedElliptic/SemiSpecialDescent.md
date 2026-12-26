# Descent of the stable centralizer of a semi-special point

Let \(F\) be a number field, \(\bar F\) its algebraic closure and
\(L^*=G^*\rtimes\theta^*\) a quasi-split twisted space, given in the Library
by a `QuasiSplitChart` `L` with group `L.group` \(=G^*\) and twist
`L.twist` \(=\theta^*\). A geometric point \(q\in G^*(\bar F)\) gives the
twisted element \(\delta^*=q\theta^*\). Its stable centralizer
\(I_{\delta^*}\subset G^*_{\bar F}\) is the closed subgroup
`L.stableInclusion q` of the base change of \(G^*\) to \(\bar F\)
(Labesse II.1.4: the product of the fixed centre \(Z_L\) and the identity
component of the centralizer of \(\delta^*\)).

## Statement

`SemiSpecialDescentStatement` asserts: for every number field \(F\), every
quasi-split chart `L` over \(F\) and every geometric point `q` such that
`L.SemiSpecial q` holds, there is a `StableModel L q`.

- `QuasiSplitChart.SemiSpecial` is Labesse's Definition III.4.1 on the
  quasi-semisimple locus: \(q\) preserves a Borel pair (`Nonempty
  (L.PreservedPair q)`), the subgroup \(J=J_{\delta^*}\) of geometric points
  (`L.J q`) is stable under \(\operatorname{Gal}(\bar F/F)\), and
  \(\zeta_\sigma=q\,\sigma(q)^{-1}\) lies in the centre \(Z_J\) (`L.centerJ q`)
  for every \(\sigma\). Galois stability of the points of \(J\) is how the
  Library expresses that \(J\) is defined over \(F\).
- `StableModel L q` is a closed subgroup \(i:I\to G^*\) over \(F\), with
  \(I\) smooth and affine, whose base change to \(\bar F\) has the same
  range (as a subgroup functor) as `L.stableInclusion q`. This is what it
  means for \(I_{\delta^*}\) to be defined over \(F\).

## Source

J.-P. Labesse, *Stable twisted trace formula: elliptic terms*, J. Inst. Math.
Jussieu 3 (2004), Lemma III.4.2, p. 503: "An element \(\delta^*\) is
semi-special if and only if \(I_{\delta^*}\) is defined over \(F\)." The
statement here is the implication from semi-special to defined over \(F\).
Labesse proves it by showing that the centralizer of \(\delta^*\) in \(J\),
hence its identity component, and the fixed centre \(Z_L\) are stable under
Galois conjugation.

The point `q` need not be rational. This is the descent used in
`ConnectedEnlargementStatement` (module `AdelicPrenorm`), whose first part
asks for a `StableModel` for every special point; a special point is
semi-special by definition (`LPair.Special`).

This file states the implication and does not prove it.
