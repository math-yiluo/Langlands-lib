# The span below a spectral cutoff

For an adelic representation $\rho$, an archimedean frame $X$ and an open subgroup $U$ of the finite adelic group, `lowEigenblocks` is the algebraic sum of `discreteEigenblock` over all complex eigenvalues $s$ with $|s|\le R$.

`EigenrowBound.low` assumes the action preserves norms. If each finite orthonormal family of discrete eigenrows with this level and cutoff has cardinality at most $C R^k$ for $R\ge 1$, the entire sum is finite dimensional with the same dimension bound. Indeed, `EigenrowBound.finite` gives finite dimension separately at every scalar. Take an orthonormal basis in each block. The disjoint union of these bases is orthonormal by orthogonality of different blocks. If its index set were infinite, one could embed a finite set of cardinality greater than $C R^k$ into it. Thus it is finite. Its span equals the indicated sum by basis expansion, and its cardinality gives the dimension.

## Transfer by inner products

`HasHilbertSchmidtTests.gramBound` concerns a connected reductive group, a spanning frame projected to norm-one directions and a compact open finite level. Assume $\rho$ acts unitarily with continuous orbits, is trivial on the canonical split component, and gives a Hilbert–Schmidt operator for every smooth adelic test. Let $z_i$ be level-fixed smooth eigenrows with scalars $q_i$. Suppose $b_i$ are vectors in another Hilbert space satisfying
$$
\langle b_i,b_j\rangle=\langle z_i,z_j\rangle
$$
for every pair. Then $b_i$ and $b_j$ are orthogonal for distinct scalars. For each $R\ge 1$ the vectors with $|q_i|\le R$ lie in one finite-dimensional subspace of dimension at most $C R^k$, for constants independent of $R$. Neither family has to be independent.

The orthogonality follows from `SmoothEigenrow.orthogonal`. The discreteness theorem of `CompactAdelicTests` places every $z_i$ in its discrete block. Apply `HasHilbertSchmidtTests.eigenrowBound` from `HilbertSchmidtCount` and the result above. The inner product graph extension gives a continuous linear map carrying $z_i$ to $b_i$ for all $i$. The image of the sum below the cutoff is the desired subspace, since taking the image cannot increase dimension. This formulation allows use of the estimate on boundary values for which only the Gram pairings are known.
