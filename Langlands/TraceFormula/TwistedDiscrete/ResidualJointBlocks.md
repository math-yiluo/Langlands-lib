# Compact-finite eigenrows in prescribed irreducible summands

Fix a maximal compact subgroup $K$ of the adelic group, an adapted frame for
its infinite factor, and a compact open finite level $U$. The subspace
`jointFiniteBlock hG hs X K U W s` is the intersection of $W$, the canonical
compact-finite subspace and the discrete eigenblock of eigenvalue $s$ at
level $U$ for the projected frame. Compact finiteness means a finite-dimensional
$K_\infty$-orbit span and invariance by some open finite level.

Given any pairwise orthogonal family of irreducible subrepresentations whose
closed sum is the residual part, `exists_jointFiniteBasis` constructs a
spanning orthonormal family in the $U$-fixed residual subspace. Each vector
lies in a joint block for one of these subrepresentations and a real
eigenvalue at least one. Such a decomposition exists by
`exists_residualSummands`. The construction does not use finite multiplicity.

## Finite orbit spans

`finite_eigenblock_span` refines the argument of `le_smoothEigenblocks` by
keeping eigenvectors in the original finite-dimensional smooth subspace
stable under the elliptic operator. The two formulas for differentiating
matrix coefficients, `ellipticValue_row` and `ellipticValue_moving`, give
symmetry on this subspace. Pairing against arbitrary vectors then gives
linearity. The finite-dimensional spectral theorem decomposes every vector
as a finite sum. For a strong eigenvector of eigenvalue $s$, the ambient
coefficient row has eigenvalue $\bar s$ by conjugate linearity in the first
slot.

For `finite_mem_joint`, take a compact-finite vector in an irreducible
summand $W$ fixed by $U$. Its infinite compact orbit spans a finite-dimensional
subspace still fixed by $U$ because the infinite and finite actions commute.
All its vectors are compact-finite, hence smooth by
`adelicL2FiniteVectorSmoothness`. Pull the subspace back to $W$ and use
`AdaptedFrame.normOne_stable` for stability under the elliptic operator.
The preceding decomposition now stays in the same summand and at the same
level and preserves compact finiteness.

## Closure and orthonormalization

The joint blocks are pairwise orthogonal by orthogonality of the summands
and of distinct elliptic eigenvalues. `orthonormal_of_orthogonal_submodules`
uses separability of the quotient $L^2$ space to orthonormalize inside each
block. For totality, write each fixed residual vector as the sum of its
projections onto the summands by `hasSum_projections_of_mem`. Those
projections commute with the group action. Approximate each projected
vector by compact-finite vectors at that same level using
`mem_closure_canonicalFiniteVectors_atLevel`, then apply `finite_mem_joint`.
The smooth row identities for nonzero unit vectors give reality and the
lower bound on the eigenvalues.
