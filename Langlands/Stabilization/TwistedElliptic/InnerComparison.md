# Inner comparisons with a descended stable centralizer

Labesse, *Stable twisted trace formula: elliptic terms*, III.4.9
(p. 509) and IV.2.1 (p. 513), uses invariance of abelianized cohomology
under inner twisting to compare a rational stable centralizer with a
descended one. This module isolates sufficient hypotheses for the
comparison of the relative complexes of IV.1 (pp. 509–510). It states
an internal generalization and a reduction. The individual lifting and
homotopy conditions below are features of the torus description.

## The geometric comparison

Work over a number field \(F\). Write \(G^*\) for the ambient group of
a quasi-split chart \(L\), and take a point \(q\) in the chart over
\(\bar F\). For a morphism \(i:I\to G\) and an isomorphism
\(e:G_{\bar F}\simeq G^*_{\bar F}\), `InnerComparison i q e` requires
the following facts.

* The point \(q\) is semi-special in the sense of `L.SemiSpecial`.
* The subgroup functor given by the range of \(e\circ i_{\bar F}\)
  equals that of the geometric stable centralizer of \(q\).
* There is a locally constant function \(d\) from the absolute Galois
  group into \(G^*(\bar F)\) satisfying
  \[
  e(\sigma g)=d_\sigma\,\sigma(e(g))\,d_\sigma^{-1}
  \quad(g\in G(\bar F)).
  \]
* On the image of \(I(\bar F)\) the same equation holds with a locally
  constant \(c\) taking values in the stable subgroup `L.I q`.

The two functions can differ. They must induce the same conjugation on
the Galois translates of the image of the subgroup. The definition
imposes no separate cocycle law on their values.

For the rational comparison, \(e=\operatorname{Int}(w)\psi\).
The ambient formula follows by conjugating `TwistedInnerForm.group_descent`,
with \(d_\sigma=w u_\sigma\sigma(w)^{-1}\). A special pair supplies
semi-specialness and local constancy of this translated cochain when it
is the cochain of the pair. The equality of ranges and the formula with
\(c\) are the two clauses of `TwistedInnerForm.IdentifiesInner`.
This description also allows a geometric comparison from a second
descended pair whenever it satisfies the same hypotheses.

## Canonical comparison

In each statement \(G\) is connected reductive, \(I\) is smooth and
affine, and \(M\) is a `StableModel` at \(q\). Take any torus resolutions
\(T\) of \(i\) and \(R\) of the inclusion of \(M\). In particular these
resolutions require the inclusions to be closed. For \(e\) satisfying
`InnerComparison`, the assertions are as follows.

* `InnerAlignmentStatement` gives an alignment of \(T\) with \(R\)
  for the map on geometric points of \(e\).
* `InnerCorrectionStatement` gives a correction for every such alignment.
* `InnerHomotopyStatement` gives a `CoeffComplex.Transport.Homotopy`
  between any two transports induced by choices of alignment and
  correction for this same \(e,T,R\).
* `InnerContinuityStatement` requires the map of each such transport
  on degree-zero classes to be continuous and open.
* `InnerCanonicalStatement` gives a topological group isomorphism
  from `T.ClassH0` to `R.ClassH0` satisfying `T.Canonical R (geomIso e)`.
  This includes existence of the choices and agreement for all of them.

`InnerCanonicalReductionStatement` asserts that the first four
statements together with `TorusResolution.InducedTransportStatement`
and `TorusResolution.InducedBijectiveStatement` imply the fifth.
Indeed a single induced transport gives the underlying bijection,
continuity and openness give a homeomorphism, and `Homotopy.onH0_eq`
identifies every other induced map with that one. Compatibility with
abelianizations of individual points and comparison of ellipticity
are separate from this assertion.
