# Smooth closed subgroup descent from geometric points

Let $E/k$ be Galois with $E$ algebraically closed, let $G$ be an affine
group scheme over $k$, and let $i:H\hookrightarrow G_E$ be a smooth
closed subgroup over $E$. Here smoothness refers to $H$ over $E$.
`GeometricTransport.pointImage` views the image of $H(E)$ as a subgroup
of $G(E)$ using the canonical comparison for points of a base change.

`exists_descent_of_pointImage` assumes that every automorphism of $E/k$
takes this subgroup into itself. It gives an affine smooth closed model
$j:J\hookrightarrow G$ over $k$ and an isomorphism $e:J_E\simeq H$
with $j_E=i\circ e$. A point of $G(k)$ belongs to the image of $J(k)$
exactly when its extension belongs to `pointImage i`.

First, `rationalConjugate_mem_galoisTransport_iff` and invariance under
the automorphism and its inverse give equality of the point subgroups for
$i$ and its Galois translate. Both sources are smooth, hence reduced and
locally of finite type. Apply `SubgroupFunctor.range_le_of_algClosed_points`
in each direction to get equality of the two subgroup functors.
`Descent.GaloisInvariantClosedSubgroup.exists_descent` now supplies the
closed model with its recovery isomorphism. Smoothness descends along the
faithfully flat quasi-compact extension of fields.

Finally, composing an inclusion with an isomorphism on its source
preserves the image. Naturality of `baseChangeCoeffEquiv` thus identifies
`pointImage i` with the image of $J(E)$. Membership in the latter is
vanishing of the equations of the closed immersion, by
`mem_range_affinePointsTarget_iff`. For a ground-field point these
vanish after extension exactly when they vanish before extension, since
$k\to E$ is injective. This last argument only requires a field extension
and the stated recovery isomorphism.
