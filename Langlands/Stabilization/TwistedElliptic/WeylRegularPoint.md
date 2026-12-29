# Strong regularity on a twisted torus

`WeylLift.regular_point` adapts the density argument of
`Elliptic.TwistedTorusRegularPoint` to geometric point coordinates in
arbitrary universes and to the first power. Given a maximal torus $C$ of
$D$ and a geometric isomorphism from another torus $T$ to $C$, it finds
a Galois-fixed point of $T$ whose image in $D$ has centralizer contained
in $C$ on every test scheme over the algebraic closure.

After base change, pull the nonempty open supplied by
`algClosedStronglyRegularTorusPoint` back along the isomorphism. Density
of rational points gives a section of $T$ whose base change lands in this
open. That section gives a fixed geometric point, and the comparison of
point coordinates identifies the inclusion of its image with the point
used in the centralizer test. `mem_torus` specializes this test to geometric
points.
