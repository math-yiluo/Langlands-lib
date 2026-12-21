# Recovering vectors with prescribed compact profiles from closed summands

This is the Hilbert space step needed when using a finiteness theorem on individual irreducible subrepresentations to study the entire selected closed span.

Let $D$ be the closed sum of a family of closed subspaces $V$, and $X$ a subspace preserved by each orthogonal projection onto $V$. Suppose all $V\cap X$ lie in one finite-dimensional space. In `inf_closure_sSup_of_finite`, their algebraic sum $Y$ is then finite-dimensional. Subtracting the projection onto $Y$ from $x\in D\cap X$ gives $z\in D\cap X$ orthogonal to $Y$. Its projection onto each $V$ belongs to $V\cap X$, so orthogonality implies that this projection has zero norm. Thus $z$ is orthogonal to all of $D$ and vanishes. This proves $D\cap X=Y$ without assuming the $V$ are pairwise orthogonal.

`exists_orbit_interpolation` applies finite-dimensional scalar interpolation to all inner products with a vector-valued orbit. Their separation of points gives a vector identity, and `finiteDimensional_of_orbit_interpolation` bounds the span by that of the sampled vectors.

`profileAtLevel` is the intersection of the finite-level fixed vectors with the prescribed scalar compact profile space. `mem_profileAtLevel` expands these conditions. For an invariant subspace with an orthogonal projection, the projection commutes with a norm-preserving group action. In `starProjection_mem_profileAtLevel` the fixed-vector condition therefore persists, and each functional used to test the projected profiles can be composed with the projection.
