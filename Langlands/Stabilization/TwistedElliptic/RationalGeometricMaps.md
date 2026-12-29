# Realizing the rational alignment on geometric groups

Given a rational alignment `A` for the comparison by $w$, put
$h=i'(A.k)w$, where $i'$ is the inclusion of the target stable group.
The data `Alignment.GeometricMaps` consist of a geometric isomorphism of the
stable groups over $\operatorname{Int}(h)\psi$ and compatible geometric
isomorphisms of the two simply connected derived covers.

This construction links the torus comparison for the rational prenorm in
Labesse, *Stable twisted trace formula, elliptic terms*, IV.2.1, p. 513,
to the comparison of enlarged points. `geometricMaps` assumes the inner
comparison for $w$, available for rational prenorms by
`RationalPrenormData.translatedComparison`. It restricts the original
comparison using `InnerComparison.subgroupIso` and composes on the target
stable group with conjugation by `A.k`. The resulting square commutes
on geometric points, hence as a square of morphisms by smoothness and
affineness. `GeometricCovers.exists_of_square` supplies the two lifts.

`GeometricMaps.tests` also assumes the ambient group is connected reductive.
It evaluates the geometric isomorphisms on tests over the geometric adeles.
The alignment equations yield the squares for the ambient torus, its
quotient and the two covering tori by the same geometric point criterion
and `GeometricCovers.onT` and `onS`. On the geometric adeles these give
the required restrictions. The translation and Galois formulas are
`TestIso.transport_forget` and `TestIso.transport_gal` with conjugator $h$.
Consequently `TestMaps.matching` applies to arbitrary choices of enlargements.
