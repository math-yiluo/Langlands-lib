# Affine naturality of barycentric triangulation

This module combines `Polyhedral.AffineEquiv` and `Polyhedral.Barycentric` in
the namespace `Langlands.Topology.Polyhedral`. Let $K$ be a finite complex
and $e : V \simeq_a W$ a real affine equivalence between finite-dimensional
real normed spaces.

## The centres

`Complex.map_barycentre` proves that the barycentre of the image of a face is
the image of its barycentre. Indeed `Complex.vertices_image` identifies the
extreme points. The finite set of vertices is nonempty by compactness and
nonemptiness of the face, using Mathlib's `IsCompact.extremePoints_nonempty`.
For such a set $S$, injectivity preserves the cardinality and lets us reindex
the sum over $e(S)$. Writing $e(v)=L(v)+e(0)$, with $L$ the linear part, the
sum of the translation terms is $|S|e(0)$. Division by the positive cardinality
gives exactly one copy of $e(0)$. This argument only uses the definition of
`barycentre` on faces with a finite nonempty set of vertices.

## The simplices

More generally, let $b$ and $b'$ choose relative interior points of the faces
of $K$ and `K.map e` respectively, with $e(b(F))=b'(e(F))$ for every $F$.
`Complex.map_hull` uses `AffineMap.image_convexHull` to identify the image
of each hull with the hull indexed by the transported faces.
`Complex.map_derived` applies this to nonempty finite chains. The face order
isomorphism and its inverse send chains to chains, so the two families of
closed hulls agree. Applying the identity for the centres gives
`Complex.map_barycentric`, the equality

$$
   e(\operatorname{sd} K)=\operatorname{sd}(e(K)).
$$

`Complex.mapFaceOfEq` transports the face order isomorphism along an equality
of complexes. `Refines.carrier_mapFaceOfEq` transports the carrier law with it.
Specializing gives `Complex.mapBarycentricFace`, an order isomorphism between
the two barycentric face posets with target the subdivision of the image.
Its `_val`, `_region`, `_dim` and `_carrier` lemmas give the direct images of
closed simplices and open cells, equality of dimensions and the commuting
square of the two barycentric carriers with `Complex.mapFace`.
