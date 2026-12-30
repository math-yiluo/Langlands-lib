# Intertwining the two twisted actions

`preservedTorusConjugacy` proves `PreservedTorusConjugacyStatement`.
Work over the algebraic closure and write
\(\alpha=\operatorname{Int}(p)\circ\theta\), \(r=qp^{-1}\).
The second automorphism is \(\operatorname{Int}(r)\circ\alpha\).

By `borelPairConjugacy` choose \(g\) carrying the first preserved
Borel pair to the second. This supplies the isomorphism \(b\) between
the tori. Preservation of the two pairs implies that \(r\alpha(g)\)
also carries the first pair to the second. Apply
`PreservedPairCentre.conjugated_range` to each member of the pair,
then `PreservedPairCentre.pair_centralizes` to conclude that
\(g^{-1}r\alpha(g)\) centralizes the first torus.

Conjugation by \(r\alpha(g)\) and conjugation by \(g\) thus agree on
the first torus. They also agree after applying \(\alpha\) there,
since the first torus is preserved. This gives the intertwining
identity on group schemes
\[
(\operatorname{Int}(r)\circ\alpha)\circ s\circ b
   =\operatorname{Int}(g)\circ\alpha\circ t .
\]
The proof finishes by evaluating this identity and the conjugation
identity for \(b\) on geometric points via `atGeom`.
