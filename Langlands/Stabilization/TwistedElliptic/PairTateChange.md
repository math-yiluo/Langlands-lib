# Change of fundamental cocycle at one splitting level

The homomorphism `AtLevel.compare` of `PairTateRelations` is independent
of the chosen representative of the arithmetic fundamental class.
`compare_eq` proves this for a fixed splitting level and fixed proofs
of splitting. The more general `total_change` compares arbitrary
cohomologous two-cocycles before passage to the lattice quotient.

This is a cochain calculation for the pair of tori arising from the
adelic complexes of Labesse, *Stable twisted trace formula, elliptic
terms*, IV.1, p. 511. It is derived from the formula for `AtLevel.total`
and the inhomogeneous coboundary in `H2π_eq_H2π_iff`.

## Calculation

Write \(a,a'\) for the cocycles and take \(b\) satisfying
\(a(g,t)+b(gt)=b(g)+g b(t)+a'(g,t)\). For a target cocharacter
\(x\), `tateCorrection` is \(B=\sum_t b(t)\otimes t x\). If
\(C_a(g)=\sum_t a(g,t)\otimes gt x\), then `tate_change` gives

\[
  C_a(g)+B=b(g)\otimes\nu x+gB+C_{a'}(g),
  \qquad \nu x=\sum_t t x.
\]

Indeed, reindex the left-hand \(B\) and the norm by left multiplication
by \(g\), distribute the tensor products and apply the identity for
\(b\) term by term. This part works for representations over any
commutative ring in the indicated universe.

For a source cocharacter \(s\) fixed by the group with \(f_*s=\nu x\),
the first component of the boundary witness is the inflated evaluation
of \(b(g)\otimes s\), locally constant by finite restriction. Its
coboundary gives the ratio of the two degree-two entries (`two_change`).
The image under \(f\) supplies the norm term above, so the evaluation
of \(B\) supplies the other component of the boundary (`one_change`).
Passing to classes and using surjectivity of the lattice quotient map
gives the asserted equality of homomorphisms. Change of level is a
separate question.
