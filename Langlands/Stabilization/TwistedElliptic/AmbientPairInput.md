# Geometric lifts of conjugation on the ambient pair

For two maps $f:A\to B$ and $g:A'\to B'$ of commutative group schemes
over a field, `TorusResolution.PairLift` records a pair of geometric
isomorphisms $a,b$ making the corresponding square commute on geometric
points. It includes a locally constant family of geometric morphisms
$Z_\sigma:B\to A'$ indexed by the absolute Galois group, satisfying

$$\sigma b(y)=b(\sigma y)g(Z_\sigma(\sigma y)).$$

It also requires a positive common exponent annihilating the geometric
kernel of $g$. These conditions come from the Galois homotopy for a
two-term complex in the convention of `CochainTransport`.

`AmbientPairLiftStatement` specializes to the covering maps between the
tori $T_{sc}\to T$ in two resolutions for subgroups of a common group.
It asserts that any geometric isomorphism between the two ambient tori
induced by conjugation in that group extends to such a lift. This is an
internal geometric input to the elliptic index comparison of Labesse
IV.1.3. No comparison of the smaller stable centralizers is hypothesized.
