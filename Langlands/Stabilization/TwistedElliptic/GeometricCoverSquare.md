# Compatible comparisons of derived covers

For two torus resolutions consider geometric isomorphisms of the ambient
and stable groups commuting with the inclusions. `TorusResolution.GeometricCovers`
records geometric isomorphisms of the two simply connected derived covers.
They intertwine the maps to the original groups and the lifted inclusion
between the covers.

This is an auxiliary construction for the comparison of abelianizations in
Labesse, *Stable twisted trace formula, elliptic terms*, IV.2.1, p. 513.
The torus maps in `TorusResolution.Alignment` control the comparison on
tori. To compare factorizations one also needs compatible maps on the
whole covers.

`GeometricCovers.exists_of_square` first passes to the identity components
of the stable groups by the base change and transport isomorphisms for
identity components. It applies `HasseChart.lift_iso` separately to the
ambient and connected stable groups. The two composites out of the stable
cover agree after projection to the target ambient group. Cancel the
derived subgroup inclusion by monicity and the central isogeny by
uniqueness on a connected reductive source.

`onT` applies the same cancellation to the ambient covering torus, assuming
compatibility with the comparison of the ambient maximal tori and their
projections. `onS` then uses compatibility of the two covering torus maps
with the torus inclusion. Here equality after the lifted inclusion suffices,
since projection reduces it to equality after the composite of the identity
component inclusion and the stable subgroup inclusion, both monomorphisms.
