# A mass test on one residual eigenbasis

`ResidualBasisMass hG` uses one smooth structure and one adapted frame for a
compact archimedean subgroup. At each compact open finite level it asks for
an orthonormal family of smooth discrete eigenvectors orthogonal to the cusp
space, with real eigenvalues at least one. Its closed span must contain the
level-fixed residual space. For every real bound $L\ge 1$ there must be a
compact set $S$ of the canonical quotient and a number $c>0$ such that

$$
  \int_S |e_i(q)|^2\,dq \ge c^2 \quad\text{whenever } |s_i|\le L.
$$

The set and the constant can depend on the level and bound. The choice of
basis can depend on the level but must work for all bounds. Only the individual
basis vectors are tested, even when the eigenvalues have multiplicity.

`canonicalCompactTests_iff_residualBasisMass` derives this criterion from
`ResidualCompact` and `TwistedDiscrete.ResidualEigenbasis`. In the forward
direction, use `exists_residualEigenbasis` and apply the uniform residual
window estimate to its unit vectors.

For the converse, `finite_eigenfamily_of_mass` applies the localized smoothing
argument of `WindowMass` directly to the family in the given window. Choose a
positive probability kernel with displacement at most $c/2$ on each of these
vectors. Multiplication by the indicator of $S$ is a contraction, so the
localized smoothed vectors have norms at least $c/2$. The localized operator
is Hilbert–Schmidt, hence compact. This forces the window index set to be
finite.

Inner products with this finite set give an injective linear map on the
algebraic sum of all residual eigenblocks in the window. Indeed the remaining
coordinates vanish by orthogonality of eigenvectors for distinct eigenvalues.
A vector on which all coordinates vanish is orthogonal to the closed span
containing it. `finiteDimensional_of_finite_coordinates` formalizes this
argument. Finite dimensionality now gives compactness by
`canonicalCompactTests_of_finiteResidualRows`. The equivalence leaves the
geometric lower mass estimate as a hypothesis in the sufficient direction.
