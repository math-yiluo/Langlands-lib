# Local orbital equality from two factorized adelic trace identities

`CalibratedAdelicTensorTraceStatement` concerns two affine group schemes
locally of finite type over a number field. A common central split torus has
injective character restriction with finite-index image on each side. The
norm-one Haar measures are right invariant, the automorphisms fix the two
central morphisms, and the selected rational norm-one points have commutative
twisted centralizers. Each side uses one compatible local measure package at
its distinguished finite place, which belongs to the designated tensor set.

On each side two restricted adelic tensors share the same subgroup family
and the same local factors away from that place. Their positive-torus averages
have the supplied trace identities for every geometric measure package at the
selected orbits. The traces are proportional by the same nonzero scalar for
both tensors. If the local orbital values for the first pair agree and its
trace on the first group is nonzero, then the local orbital values for the
second pair agree.

`calibratedAdelicTensorTrace` splits the tensors with
`adelicFinitePlaceExterior`. The fixed exterior factors and the assumed
nonzero trace allow `normOneFinitePlaceCalibratedTrace` to
transfer the calibration to the second pair. This implements the comparison
of two distinguished-place tests in the setting of the isolated geometric
terms of Henniart–Lemaire (2011), I.6.8–I.6.9, printed pp. 49–51.
