# Ordinary elliptic vanishing under the sharp average

In the ordinary unramified case of Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, X.6.1(ii), pp. 1220–1221, \(G_\sharp\)
is the adjoint group. `SharpOrdinaryStatement` asserts that the trivial
character average of a bi-\(K\)-invariant test has zero elliptic
coordinates if \(G\) is not a torus. This includes the unit case of
X.6.2(ii), pp. 1222–1223. The statement also gives the fixed vectors
detected by individual nonzero translated traces.

The local field has characteristic zero and is nonarchimedean.
`OrdinaryCharacters` supplies compactly supported continuous functions
representing the tests and descent of the trace to invariant classes.
The trace is the character of `TraceFormula.Ordinary.UnitaryClass`
for the specified Haar measure. The fixed vector condition on a
constituent at \(a\in G_{\mathrm{ad}}(F)\) uses the subgroup of \(k\)
with \(a^{-1}ka\in K\).

`OrdinarySpectrum.elliptic` records evaluations on the specified
elliptic triplets. Each row is a finite complex linear combination of
irreducible unitary classes. One takes the full elliptic family to read
vanishing of these coordinates as vanishing of the elliptic component.
The local representation theory used on p. 1221 is explicit input in
`principal`. If a constituent admits a fixed vector for a sharp
translate of the compact, the triplet has an unramified principal
series presentation. `SphericalPacket` records the following properties
of this presentation.

* The space \(V\) models the real space of the inducing torus modulo
  the split centre. It has dimension zero only when \(G\) is a torus.
  The element \(r\) of the finite abelian \(R\)-group acts without
  nonzero fixed vectors on \(V\).
* The row is \(\sum_{\chi\in\widehat R}\chi(r)[\pi_\chi]\).
  The group \(R\) is written additively and `AddChar R ℂ` indexes
  its characters.
* The adjoint quotient acts transitively by permutations of the
  constituents, compatibly with evaluation on translated tests.

These hypotheses isolate the unramified classification and character
expansion from the calculation of the averaged traces. They are
required only for rows meeting the indicated fixed-vector condition.
The assertion works for any subgroup and family satisfying the stated
inputs, in particular for the hyperspecial application when those
inputs hold.
