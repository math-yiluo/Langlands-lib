# Weyl comparison from the stable centralizer criterion

`AdmissibleTriple.weylComparison_of_central` proves
[`WeylComparisonReductionStatement`](TripleWeylCriterion.md). It reduces the
comparison used in Labesse, *Stable twisted trace formula: elliptic terms*
(2004), IV.3.4 and V.4.2, to `AdmissibleTriple.CentralWeylCriterionStatement`.
That premise compares stable centralizers for a single normalizer acting on
the coinvariant torus.

For the descent condition in both directions, apply
[`identifies_iff_discrepancy`](TripleDiscrepancy.md). The reverse implication
only needs twisted conjugacy and the prescribed Weyl membership of all discrepancies.

In the forward direction choose an alignment from the canonical transport
witnessing equivalence of the special pairs. Its adjustment $k$ lies in the
stable centralizer of the target, so the corrected conjugation by $kx^{-1}$
yields a [frame](TripleFrame.md). The [comparison of special
characters](SpecialTateTransport.md) gives equality of the two geometric
characters on fixed cocharacters matched by the frame. `Frame.endoPairs`
then transports the endoscopic root and coroot pairs.

To recover the original map $w$, compose the inverse frame map with $w$. The resulting automorphism has representative $x^{-1}(kx^{-1})^{-1}=k^{-1}$. The stable centralizer criterion places it in the Weyl group of the centralizer of the conorm. This group lies in the endoscopic Weyl group, whose elements preserve the root and coroot pairs. Composing with the frame map gives the assertion for $w$.
