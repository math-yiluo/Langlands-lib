# The comparison at a rational special prenorm

Labesse (2004), Lemma IV.2.1, p. 513, identifies the degree-zero
abelianized cohomology of adelic classes for a rational point and its
special prenorm. This uses the inner twisting in Theorem III.4.9,
p. 509. Proposition V.3.1, pp. 526–527, applies the identification to
characters and orbital integrals.

`RationalTransportStatement` fixes a geometric witness \(w\) carrying
\(p\) to the special point \(q\), including the equality of the
translated cochain with that of a special pair. It asserts that \(p\)
is quasi-semisimple and that ellipticity of \(p\) is equivalent to
`M.Elliptic` for any descended stable model of \(q\). The latter tests
the split component of the stable centre against that of the twisted
centre as in §V.1, p. 523. For every pair of torus resolutions the
statement asks for the canonical topological group isomorphism on
adelic-class cohomology induced by \(g\mapsto w\psi(g)w^{-1}\).

## Specifying the map on all classes

The following is a cochain formulation of the inner comparison, derived
using the tori of §IV.1 and `CochainTransport`. The geometric conditions
specify how to compare two resolutions even when the chosen tori
correspond only after further conjugation.

* `Alignment` adjusts the given geometric map by conjugation by a point
  of the target stable subgroup. Its map on the ambient torus is this
  adjusted map. The maps on the two covering tori and the quotient torus
  must commute with \(r:T_{sc}\to T\), \(f:S_{sc}\to T_{sc}\) and
  \(v:T\to V=T/S\), respectively. These equalities are tested on
  geometric points.
* `Correction` expresses the discrepancy of the aligned torus map \(t\)
  with the Galois action. In additive notation, for every \(x\in T(\bar F)\)
  it requires
  \[
    \sigma t(x)-t(\sigma x)
       = r'\big(f' Z_\sigma(\sigma x)+V_\sigma(\sigma v(x))\big).
  \]
  The geometric homomorphism \(Z_\sigma:T\to S'_{sc}\) must kill
  elements of \(\ker v\) central in the ambient group. The other term
  uses \(V_\sigma:V\to T'_{sc}\). For the second correction the equation
  on geometric points is
  \[
    f'W_{\sigma,\tau}\sigma\tau =
      \sigma V_\tau\tau+V_\sigma\sigma\tau-V_{\sigma\tau}\sigma\tau.
  \]
  Each family of homomorphisms over the algebraic closure is locally
  constant in the Galois variables.
* `Alignment.Induces` compares a `CoeffComplex.Transport` with these maps
  on representatives over the geometric adeles. The first homotopies
  use \(Z_\sigma r\sigma\) and \(V_\sigma\sigma\), and the second uses
  \(W_{\sigma,\tau}\sigma\tau\). Their action on triples therefore
  specifies the comparison also on classes outside the adelic image.

`Canonical` requires existence of an alignment, of corrections for each
alignment and of transports for each correction. Every such transport
must induce the given map on cohomology. `canonical_unique` proves
uniqueness by fixing one alignment, correction and transport, and applying
the two agreement conditions to each class. Existence and agreement for
the rational comparison are assertions of `RationalTransportStatement`.

## Compatibility

For every connected enlargement, `Enlargement.Compatible` requires that
the two ambient abelianizations of each \(g\in G(\mathbb A)\) give
corresponding classes. It also requires that the projected abelianization
of a rational-side adelic coset map to the class of its corresponding
special transporter. The correspondence uses the same \(w\) and is
tested on the local sections in `Enlargement.Corresponds`.
