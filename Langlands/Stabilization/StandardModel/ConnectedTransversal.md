# Elliptic transversals and the recursive constants

`connected` constructs the elliptic transversals required by the
recursion for the connected finite-centre case of Arthur, *Unipotent
Automorphic Representations: Global Motivation*, Theorem 8.1, §8.

Fix a maximal torus in the given connected reductive matrix group.
An elliptic element has finite order by `EllipticLift.finite_order_of_weyl`,
and `TorsionContainment.into` conjugates it into the torus.
Ellipticity is preserved by the conjugation isomorphism, by the
central quotient comparison for elliptic elements. The elliptic points
of this torus are finite by `EllipticTorus.finite`. Take the image of
this finite set under the orbit map and choose one point from each
orbit in the image. Equality of orbits of conjugate elements proves
both completeness and uniqueness of the representatives.

`constants` now instantiates `SigmaRecursion.value` without any
enumeration assumptions. Its support follows from the recursion.
`reduce` applies `TorusTransport.reduce` with these choices. For the
full `SigmaStatement` the remaining inputs are `TorusComparisonStatement`,
`CentralQuotientRealizations` and `SigmaConnected.Disconnected constants`.
