# Comparing indices through a projection

`MovingPairComparisonStatement` isolates the cohomological argument for
comparing the cokernel orders of two torus resolutions over the same
number field. The construction comes from the degree-one map in
`EllipticIndex` and the anisotropy argument in Labesse, *Stable twisted
trace formula: elliptic terms* (2004), Lemma IV.1.3, pp. 511–512.

For each resolution, `MovingPair` gives a factorization
$T_{sc}\xrightarrow{q}Q\xrightarrow{d}V$ of the composite $vr$. It
requires an anisotropic torus $K$ and a morphism $K\to T_{sc}$ giving a
short exact sequence of adelic class groups with quotient map induced by
$q$. Applying adelic classes to $q,v$ gives `projection` from the ambient
pair to the pair $Q\to V$ in degrees $-2,-1$.

A `MovingPair.Comparison` gives transports in the sense of
`CochainTransport` between the ambient pairs and between the projected
pairs. The two nontrivial coefficient maps in each transport must be
bijective. The projections must commute both with these coefficient maps
and with their Galois corrections $U$. If the covering tori $S_{sc}$ of
both stable sides are anisotropic, the asserted conclusion is equality of
the two degree-one cokernel orders.
