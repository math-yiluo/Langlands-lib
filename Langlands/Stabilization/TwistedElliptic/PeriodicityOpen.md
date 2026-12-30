# From finite-place shifts to an open subgroup

The openness arguments here combine `SimilitudeNormMultiplierGeometry`,
`AdelicSmoothLocalOpen`, and the two torus quotients in `AdelicPrenorm` and
`TorusResolution`.

For an fppf quotient with connected reductive source and connected
reductive kernel, smoothness follows from surjectivity in characteristic
zero for affine groups of finite type. The kernel gives geometrically
connected fibres by `geometricallyConnected_of_connected_kernel`.
`isOpenMap_of_smooth_surjective_geometricallyConnected` now applies to the
full adelic point map. At infinity alone, smoothness suffices. The proof
transports the complete-field openness theorem through the affine point
homeomorphisms and takes the finite product over all infinite places.

Let \(U\) be a subgroup of relative classes containing the ambient image,
and let \(W\) be its inverse image in \(V(\mathbb A_F)\) under the class
edge. By `ambientToClasses_ambientEdge`, \(W\) contains the image of the
original torus under \(R.v\). The preceding archimedean argument therefore
puts a neighbourhood of one in the infinite factor into \(W\), even when
the kernel of \(R.v\) is disconnected.

The enlarged quotient \(P.v\) has torus kernel \(P.S\), so it is open on
all adelic points. Suppose the edge of \(P.v(t)\) lies in \(U\) for all
sufficiently small \(t\) with trivial infinite component. Taking finite
parts commutes with \(P.v\). Openness gives the analogous containment in
\(W\) for the finite parts of all sufficiently small points of \(V\).
Combining both parts yields an identity neighbourhood in \(W\).
`ThreeTori.finiteIndex_of_classEdge` finishes under the stated hypothesis
on the index of the class edge.
