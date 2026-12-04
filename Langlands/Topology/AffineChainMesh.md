# The mesh of barycentric subdivisions in a standard simplex

This module proves the mesh estimate for barycentric subdivision. It follows
Hatcher, *Algebraic Topology*, Section 2.1, proof of Proposition 2.21, step (1),
for affine chains of the standard simplex `Convexity.StdSimplex ℝ ι` over a
finite type `ι`. The subdivision operator `sd` is the one of
`Langlands.Topology.AffineChain`.

## Distances and hulls

* `coords s : ι → ℝ` is the weight vector of a point `s` of the standard simplex.
  Distances are measured by the sup norm `‖coords s - coords t‖`.
* `Mesh v r` says that all distances between the vertices of the tuple `v` are at
  most `r`.
* `InHull v p` says that `p` is a convex combination `iConvexComb s v` of the
  vertices of `v`.

`coords_iConvexComb` computes the weights of a convex combination.
`norm_sub_iConvexComb_le` bounds the distance from a point to a convex
combination by the largest distance to the combined points.
`norm_sub_bary_le` shows that the barycenter of a tuple with `k + 1` vertices and
mesh at most `r` is at distance at most `k / (k + 1) * r` from each vertex. The
distance to the vertex itself is zero, and the other `k` distances are at most
`r` and enter with weight `1 / (k + 1)`.

## The estimate

`mem_support_sd` states the following. Let `v` have `k + 1` vertices and mesh at
most `r`. Then every tuple `w` in the support of `sd (k + 1) [v]` has all its
vertices in the hull of `v` and mesh at most `k / (k + 1) * r`. The proof is by
induction on `k`. A tuple of `sd (k + 1) [v]` is `Fin.cons (bary v) w'`, where
`w'` lies in the support of the subdivision of a face `v ∘ i.succAbove`. By
induction, `w'` lies in the hull of that face and has mesh at most
`(k - 1) / k * r ≤ k / (k + 1) * r`. Each vertex of `w'` is a convex combination
of vertices of `v`, so it is at distance at most `k / (k + 1) * r` from
`bary v` (`norm_sub_bary_le`), and `mesh_cons` assembles the bound.

`map_mem_supported` extends a statement about basis elements to chains
supported on a set (`Finsupp.supported`). With it, `sd_mem_supported_mesh`
passes the estimate to chains, and `mesh_of_mem_supported_sd_iterate` iterates
it: the `m`-fold subdivision of a chain of tuples with mesh at most `r` consists
of tuples with mesh at most `(k / (k + 1)) ^ m * r`. `norm_sub_of_mesh` bounds
the distance from the first vertex of a tuple to any point of its hull by the
mesh.

## The standard simplex

`mesh_vertices` shows that the vertices `StdSimplex.single i` of the standard
simplex, enumerated through `Fintype.equivFin ι`, form a tuple with mesh at most
`1`. `norm_coords_map_sub_le` shows that
`StdSimplex.map g` along an injective map `g` does not increase distances; these
maps include the face inclusions.
