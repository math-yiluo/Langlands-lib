# Normalization on the entire unitary torus

`StandardUnitaryStatement` concerns a `StandardPair` as defined in
`StandardLine`. Work over a nonarchimedean local field with an affine
connected reductive group locally of finite type. The pair specifies
two parabolics with common Levi, trivially intersecting radicals and
reciprocal moduli, the modulus compatibility and compact subgroup
hypotheses for compact adjunction, an irreducible admissible inducing
representation with invariant positive form and the two continued
compact standard integral operators \(J,J'\). Use the norm of the
compact pairing. The pair includes the convergence domains, the
common generic scalar hypothesis for the two round trips, normalized
vector-functional pairs, and nonvanishing of the rational composite
scalar \(S\) with \(S^{-1}\) regular at unitary characters.

Write \(\chi\) for inclusion of the unitary unramified torus into
the unramified characters. `StandardPair.GlobalNormalization` gives a
product \(q\) of unitary basis pole factors and regular functions
\(m,d\) such that in the rational function field
\[
 S^{-1}=q^2m/d .
\]
`TorusNormalization` gives the following properties, with all
functions evaluated on \(\chi(y)\).

* Both \(m\) and \(d\) are nowhere zero and \(q^2m/d\) is nonnegative
  real. The set where \(q\ne0\) and both original operators are
  regular is dense.
* Each of \(qJ,qJ'\) extends to a `ClearedFamily` on the whole torus.
  Each extension has a polynomial operator numerator and one regular
  denominator nonvanishing on the torus. Agreement holds throughout
  the respective original regular region on the torus.
* Write \(A,B\) for the extensions, \(\sigma=m/d\) and
  \(u=(\sigma\overline{\sigma})^{1/4}\) using the principal branch.
  The operators \(uA\) and \((\sigma/u)B\) are inverse complex linear
  isometric equivalences. They satisfy `BalancedUnitary`, including
  continuity on each fixed vector. Their columns and the unit phase
  \(\sigma/u^2\) are real analytic after pullback by any map from a
  real normed space, at each point where all character evaluations
  of the pullback are real analytic.

This result uses one choice of \(q\) over the entire torus. The
motivation is the normalization and adjunction of intertwining
operators in Arthur, *Intertwining operators and residues I. Weighted
characters* (1989), §2, Theorem 2.1, pp. 28–29, and the opposite
factors in *Canonical normalization of weighted characters and a
transfer conjecture* (1998), §2, pp. 5–8. Compatibility between
different pairs of parabolics is a separate question.
