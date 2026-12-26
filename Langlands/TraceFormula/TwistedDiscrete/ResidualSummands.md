# Orthogonal summands of the residual spectrum

`residualPart hG` is the intersection of the discrete part of the canonical
unitary action with the orthogonal complement of the subspace defined by
almost-everywhere cuspidality. The Hilbert space is the automorphic $L^2$
space on the quotient by rational points and the positive split centre.

`exists_residualSummands` gives a set of mutually orthogonal irreducible
closed invariant subspaces contained in this intersection whose closed sum
equals the intersection. This choice is independent of any elliptic frame or
compact open level. Irreducible copies are kept separate even if equivalent.
The result makes no assertion of finite multiplicity or decay of constant
terms.

## Derivation

`orthogonal_irreducibles_in` extends the maximal family argument in
`DiscretePartHilbertSum` to any closed invariant subspace $D$ contained in
the discrete part. Zorn's lemma applies to sets of pairwise orthogonal
irreducible subrepresentations contained in $D$, since the union of a chain
preserves both conditions. Let $P$ be the closed sum for a maximal family.
Then $P^\perp\cap D$ is closed and invariant. If it is nonzero,
`exists_irreducible_le_of_le_discretePart` supplies an irreducible summand
orthogonal to the family, contradicting maximality. The difference between
any vector of $D$ and its projection onto $P$ lies in that zero intersection.
This applies to `residualPart` by invariance of the discrete and cuspidal
subspaces and unitarity.

`hasSum_projections_of_mem` shows that every vector in a closed sum of
pairwise orthogonal complete subspaces is the sum of its orthogonal
projections. Mathlib's `OrthogonalFamily.range_linearIsometry` represents
the vector by square-summable coordinates. Applying any one of the
projections to the convergent series kills the other coordinates and fixes
its own. This proves the projection formula without a totality assumption
in the ambient space.
