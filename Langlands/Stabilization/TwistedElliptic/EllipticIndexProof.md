# Finiteness and independence of the twisted elliptic index

`ellipticIndex` proves `EllipticIndexStatement`, the finiteness and comparison
result for the cokernel in Labesse (2004), IV.1, Lemma IV.1.3. The common
order at elliptic points is the factor \(d(L)\) of V.2.

Let \(R\) resolve the inclusion of the stable centralizer of a quasi-semisimple
rational point \(p\) into \(G\). The map `R.shiftedInclusion` goes from the
adelic-class complex of \([S_{\mathrm{sc}}\to T\to V]\) to that of
\([T_{\mathrm{sc}}\to T\to 1]\), with the last term in degree zero.
On degree-zero cohomology its target is `R.AmbientClassH1`.
By `ambientClassFinite` this group is finite. The quotient map onto
`R.DegreeOneCokernel` is surjective, so the cokernel is finite as well.

To compare two elliptic points \(p,q\) with given resolutions \(R,S\),
`ellipticComparison` supplies resolutions \(R',S'\) with equal indices.
For these choices the fixed subgroups of the twisted actions on the two
ambient tori give a projection of complexes by taking quotients termwise.
`MovingPair.ker_projection` identifies the image of the shifted inclusion
on cohomology with the kernel of this projection on cohomology.
The conjugacy of the preserved tori then gives the comparison via
`resolutionConjugacy`.

At each point `relativeLift` supplies a lift between any two resolutions.
The induced isomorphism of cokernels gives equality of their orders by
`resolutionIndex_of_relativeLift`. Both points are quasi-semisimple by
ellipticity, so this applies at \(p\) and at \(q\). The reduction
`ellipticIndexStatement_of_inputs` combines the quotient argument with
the equalities
\[
  d(R) = d(R') = d(S') = d(S).
\]
