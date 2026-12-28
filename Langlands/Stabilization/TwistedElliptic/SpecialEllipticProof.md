# Invariance of ellipticity for special points

`specialElliptic` proves `SpecialEllipticStatement`. Suppose \(y\)
identifies two special points and \(M,N\) are their stable models.
By `TwistedInnerForm.Identifies.innerComparison` and
`InnerComparison.subgroupIso`, conjugation \(g\mapsto y^{-1}gy\)
restricts over the algebraic closure to an isomorphism between the two
models with inner Galois discrepancy.

Take a witness \(a:A\to M.I\) to ellipticity. By
`InnerComparison.splitComponent` in `SpecialCentralDescent`, the
transport of \(a\) descends to a split component \(b:A\to N.I\).
On geometric points, `transport_points` and `InnerComparison.square`
give
\[
 N.i(b(x))=y^{-1}M.i(a(x))y=M.i(a(x)).
\]
The last equality holds because the ambient composite of \(a\) is a
twisted split component, so its image is central. The two composites
are equal as morphisms by `EllipticTransport.hom_ext_geom`, applied to
the smooth affine split torus \(A\) over a number field. Hence the
composite of \(b\) is a twisted split component as well. Applying this
argument to the inverse identification gives the reverse implication.
