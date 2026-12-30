# Compact open slices away from a finite set

The outside factor of an adelic box belongs to the subgroup of points
trivial at the exceptional places. `awaySet` views a set in the outside
part of a subgroup as a set in this factor of the ambient adelic group.
These definitions support the slice criterion in `ProjectionBoxAssembly`.

Let $S$ be the full preimage of $T$ under the adelic map induced by $\pi$.
`outsideMap` restricts the map to points trivial on a finite set $s$.
The restriction is continuous, and `awaySet_image` expresses its image
using the corresponding homomorphism of the ambient outside factors.
Consequently `hasSlice_outsideMap` applies the subgroup criterion to a
subgroup $C$ of the outside part of $S$. The slice in the kernel parameters
is the inverse image of `awaySet C` under the outside map induced by $k$.

If the adelic map is open, its expression under `finiteSetDecomposition`
is an open product map. Both factors are open by `isOpenMap_prodMap_iff`.
The restriction of the outside factor to $S$ is still open. Indeed, the
image of a relatively open set is the intersection of the image of an
ambient open set with the outside part of $T$, by the full preimage
hypothesis.

Suppose the ambient adelic group is locally compact, $S$ is closed, and
$s$ contains every infinite place. Projection to the finite adeles is a
continuous injection on the outside part of $S$, since equality can be
checked at all places. This proves total disconnectedness. The outside
part is closed, so van Dantzig's theorem gives a compact open subgroup
$C$. Its image under the open projection is again compact and open.
When $k$ induces a closed embedding on adelic points, the kernel slice
is compact by two closed embeddings, first the adelic map and then the
inclusion of the outside factor. When the image of $k$ lies in $S$,
continuity of the restriction gives the neighborhood property for this
slice.
