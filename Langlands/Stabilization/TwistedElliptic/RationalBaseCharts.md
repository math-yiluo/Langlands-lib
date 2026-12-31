# Matched charts at the rational base

`Enlargement.Inner.BaseIdentification.localChartsAt` derives simultaneous
charts for a rational base stabilizer from `BaseIdentification`, assuming
that the rational subgroup is connected reductive and its inclusion is
closed. The construction uses the adelic image and the geometric point
formula in the identification. It does not require admissibility of the
base representative.

Write \(a:A\to B\) for the rational inclusion, \(i:I\to H\) for the
model inclusion and \(f:A_{\bar F}\simeq I_{\bar F}\) for the given
isomorphism. Suppose \(C\) matches the ambient representations
\(\rho,\tau\). On the stabilizers, the matching matrix is
\(\tau(j(w))C\) by the point formula for \(f\). To differentiate this
identity, take a common extension of the completion and \(\bar F\) by
embedding the latter in an algebraic closure of the completion.
`GeometricTransport.intertwine_algebra` gives a conjugating matrix over
the dual numbers there. Reduction of this matrix conjugates the two
tangent matrices by `conjugate_matrixUnit`.

The linear map of Lie kernels used here is the one induced by \(f\),
with the base change identifications at the completion and over
\(\bar F\). It is independent of the matched pair. Pullback of the
representation commutes with restriction to \(A\), so
`kernelDifferential_pullAlong` gives the comparison in the form required
by `CompatibleDifferentials`. Finally `atOnly_image` realizes the local
groups on both sides. The equality of the rational stabilizer with the
adelic image of \(a\) allows `common_of_compatible` to supply the charts
and the common comparison of tangent bases at the given place.
