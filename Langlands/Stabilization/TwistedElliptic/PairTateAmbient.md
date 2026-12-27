# The ambient presentation and the sign of the quotient map

For an `EndoscopicTorus` write \(X\) for geometric cocharacters,
\(r:T_{\rm sc}\to T\) for the map in the resolution and
\(v:T\to V\) for the quotient map. The ambient module in
`MatrixPairing.globalData` is the algebraic fundamental group \(M\)
at the choice of torus in `EndoscopicRootsCover`.

`ambientPresentation` presents \(M\) by \(X(r)\). The quotient defining
\(M\) uses the preimage of \(T\) in the simply connected cover. The
two directions of `projection_eq_zero_iff` compose a cocharacter with
the base change of `scIsoC` or its inverse. The resulting identification
of images gives exactness. Equivariance and surjectivity come from the
quotient action and quotient map.

For the inclusion \(i:V\to T\) denoted `image`, evaluation of
`difference_geom` on the identity gives \(X(i)X(v)=1-\theta_*\).
Writing \(p:X(T)\to M\) for the projection, `imageProjection` is
\(-pX(i)\). Thus `MatrixPairing.imageProjection_v` gives
\[
  -pX(i)X(v)x = p(\theta_* x) - p(x)
              = \mathrm{pull}(p(x))-p(x).
\]
This computes the composite in the ambient module. Identifying the
image and kernel of \(-pX(i)\) is a separate step in constructing the
relative presentation in `PairTateSquare`.
