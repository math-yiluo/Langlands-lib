# Test models on a disjoint union of rational point groups

Arthur, *A stable trace formula I*, §1, pp. 13–14 of the retained PDF,
fixes a central induced torus and a character and uses functions transforming
by the inverse character. This module combines that convention with the
component submodule of `Ordinary.Products` and the common central torus of
`Stabilization.Geometric.MultipleHom`.

## Topology and density

For a family of test models $D_i$ on sets $X_i$, a test on the tagged union
$\coprod_i X_i$ belongs to `TestModel.components D` precisely when its restriction
to each summand belongs to $D_i$. Give it the topology induced by restriction
into the product of the test spaces. This construction works for arbitrary
index types. On a finite family, as for a reductive K-group, this is also the
usual finite direct sum topology.

The induced topology is already locally convex over the reals and makes
addition and complex scalar multiplication continuous. Hence passing to
the locally convex topology of `TestModel` preserves it (`components_topology`).
Restriction and assembly are inverse continuous linear maps
(`componentsEquiv`). For pointwise identity maps with dense image on each
component, take their product, which is continuous and injective when the
component maps are. The product has dense range by `DenseRange.piMap`.
Conjugating by the two restriction equivalences proves `components_dense`,
including the identity on function values.

## Rational components

For `G : MultipleGroup F` use the actual rational points of each component.
For `Z : CentralTorus G`, `RationalTest.center Z i` is the image of $Z(F)$
in the $i$th point group. Centrality gives normality. The closed subgroup
monomorphism is injective on points, so `centerEquiv` identifies $Z(F)$
with this image. Transport a single circle-valued character $\zeta$ along
these equivalences. If the component models are equivariant for the
transported characters, `central_law` gives
$$
 f(i,\iota_i(z)g)=\zeta(z)^{-1}f(i,g).
$$
This step is algebraic and does not require a topology on $F$.
`kFamily_dense` gives the density implication on the tagged point space
of a `KFamily` from the individual continuous dense inclusions.
