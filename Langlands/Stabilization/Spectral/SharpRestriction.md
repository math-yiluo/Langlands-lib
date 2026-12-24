# Restriction of scalars and the projected unit

`SharpRestrictionStatement` expands the reduction at the end of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
X.6.2(ii), pp. 1222–1223. The reference there to III.6.3 concerns the
particular triples whose construction is in III.6.2, pp. 379–382.

In the twisted exceptional case one uses a finite extension \(E/F\)
and the restriction of scalars of a simply connected split group \(H\)
with a pinned automorphism. The systems on p. 382 have roots. A point
preserving a rational pinning identifies the inner twists on the
endoscopic side with ordinary groups as on p. 381.
`Sharp.Particular` records the features of this presentation used
here, allowing any nonempty root system. The point identification is
the rational map of the scheme isomorphism followed by
`AffineWeil.basePointsEquiv` in affine coordinates. It respects the
twists in the chosen charts.

`Sharp.Transport` takes the identifications on ordinary and sharp
points, compatibility with the rational maps and conjugation, and
transport of tests and their invariant classes as input. It is assumed
that the compacts correspond. The statement gives a bijection of the
finite sharp quotients, intertwining of the sharp actions, transport
of the compact unit and commutation with the normalized trivial
projection for arbitrary representatives.

With the particular presentation the split group is nontoral.
The elliptic vanishing conclusion is for each linear form whose
evaluation is obtained by transporting the test and applying a linear
functional to the split elliptic coordinates of `Sharp.TwistedSpectrum`.
This includes each transported coordinate itself. The geometric
classification giving the presentation, the point and test comparisons
and the identification of elliptic spectra are inputs to the reduction.
