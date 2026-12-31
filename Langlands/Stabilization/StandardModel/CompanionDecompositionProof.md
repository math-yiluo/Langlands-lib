# Proof of discreteness for companion actions

For a closed invariant subspace $W$ of a test action, restrict the group
action and compress each integrated operator to $W$. The inclusion and
orthogonal projection are bounded. Vectorwise integration commutes with
the projection, and compression preserves trace class. Thus we again
have a test action. Unitarity passes to the restriction.

Suppose a test acts by a nonzero operator $A$ on a unitary test action.
The trace-class hypothesis gives the Hilbert–Schmidt property and hence
compactness. The nonzero compact symmetric operator $B=A^*A$ has an
eigenvector $x$ for some $\lambda\ne 0$, and the eigenspace is finite
dimensional. For every closed invariant subspace, its orthogonal
projection commutes with the group and hence with $A$ by integration.
Taking adjoints gives commutation with $A^*$, so the projection of $x$
still belongs to the $\lambda$-eigenspace of $B$. The finite-dimensional
projection criterion `mem_discretePart_of_starProjection_mem` now puts
$x$ in the discrete part. In particular this part is nonzero.

Apply the restriction construction to the orthogonal complement of the
discrete part. If the complement were nonzero, Hecke nonvanishing would
supply such an $A$ there. But every irreducible closed invariant subspace
of the restriction maps into the discrete part of the original action by
`IsIrreducibleSubrepresentation.map_subtype`. Its image also belongs to
the orthogonal complement, so it vanishes. This forces the restricted
discrete part to be zero, a contradiction.

Finally the kernel of $R+1$ is closed and invariant by commutation. Its
restricted unitary test action has full discrete part by the preceding
argument. Use `exists_orthogonal_irreducible_family` to obtain a pairwise
orthogonal family with dense span and lift the family index to the
specified universe. `IsHilbertSum.mkInternal` gives the Hilbert sum.
The restrictions to its members intertwine the inclusions by construction
and are topologically irreducible by `irreducible_invariantSubmodule`.
