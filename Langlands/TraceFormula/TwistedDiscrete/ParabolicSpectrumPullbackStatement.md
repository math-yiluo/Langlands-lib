# Transport of the parabolic spectrum

`ParabolicSpectrumPullbackStatement` is an internal comparison for the twisted
right action. This file states the comparison. It concerns the closed submodules
`parabolicSpectrum` of `AdelicParabolicSpectrum` on the canonical quotient.

Let \(X,Y\) be inducing parabolics in a connected reductive group over a number
field. Suppose \(a=\tau^{-1}\) carries the parabolic and the Levi of \(Y\)
isomorphically onto those of \(X\), by \(e,m\) in the indicated commutative
diagrams. The two root presentations may have different maximal split tori,
positive systems and forms on character spaces.

* For each real \(R\) there is a real \(S\) such that \(S\)-regularity for
  \(Y\) of \(e^*\lambda+i\nu\) implies \(R\)-regularity for \(X\) of
  \(\lambda\). The bound is uniform in the complex parameter \(\lambda\) and in
  every real character parameter \(\nu\) of the target parabolic.
* Suppose in addition that the unipotent radicals correspond under \(e\) and
  that \(a\) takes the compact of \(Y\) onto that of \(X\). Let \(\chi\) be a
  continuous circle character trivial on the canonical rational subgroup
  \(A_G G(F)\). Then \(\Theta\) is a relative packet for \(X\) if and only if
  \(g\mapsto\chi(a g)\Theta(a g)\) is one for \(Y\). On the canonical quotient
  let \(U\) be `quotientCharacterMultiplier` followed by `canonicalL2Iso` for
  \(\tau^{-1}\). A vector belongs to the spectrum for \(X\) if and only if its
  image under \(U\) belongs to that for \(Y\). On the entire quotient Hilbert
  space the right action satisfies
  \[
     \rho(g)U f=\chi(a g)\,U\rho(a g) f.
  \]

## Derivation and normalizations

`eisensteinRegularityAmbientTransport` identifies the regularity test for \(Y\)
with that on its transport by \(a\). The two diagrams identify the images of the
parabolic and the Levi there. This permits `rootPresentationRegularityComparison`
with a change of threshold. The real part is unchanged by addition of \(i\nu\),
as in `EisensteinLine.isRegularParameter_add_imaginaryParameter`.

The intended inputs for the second assertion are `InducingFormPullbackStatement`
and `RelativePacketPullbackStatement` with **zero** shift, first for the given
transport and then for its inverse with character \((\chi\circ a)^{-1}\).
The packet calculation uses pointwise functions. The submodule comparison
uses the unitary on almost-everywhere classes for `canonicalMeasure`.
The order of the two factors in \(U\) fixes the scalar in the last formula by
`quotientCharacterMultiplier_covariance` and `canonicalL2Iso_rightAction`.
The separate assertion about regularity allows arbitrary imaginary shifts even
though the packet equivalence only uses the unshifted action.
