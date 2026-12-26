# An orthonormal residual eigenbasis before spectral counting

`residualEigenblock` intersects a level-fixed discrete smooth eigenblock for
the projected frame with the orthogonal complement of the full cuspidal space
in canonical automorphic $L^2$. The scalar in the definition is complex.

For a compact infinite subgroup and an adapted frame,
`exists_residualEigenbasis` constructs, at each open finite level, an
orthonormal family of residual eigenrows whose closed span contains the
fixed residual space. Each eigenvalue is real and at least one. The argument
requires neither a polynomial count nor finite multiplicity.

The construction uses two density steps.

1. `residualEigenblock_dense` starts with `AdaptedFrame.discretePart_le_normOne`
   and `discreteEigenblock_dense`. Project the resulting algebraic sum onto the
   orthogonal complement of the cuspidal space. Cuspidal projection preserves
   the level and the eigenrow equation by invariance, and lands in the discrete
   part by `cuspidal_le_discretePart`. Subtracting this projection therefore
   preserves the block. Continuity and the identity on the orthogonal complement
   give the required density.
2. `orthonormal_of_orthogonal_submodules` applies Gram–Schmidt separately to a
   dense sequence in each submodule and discards zeros. The normalized sequence
   has the same algebraic span, and the surviving vectors lie in the original
   submodule even when it is incomplete. Orthogonality across submodules allows
   the families to be combined. For the application, second countability of the
   quotient and finite volume supply separability of canonical $L^2$.

Finally `SmoothEigenrow.real` and `SmoothEigenrow.one_le_re` give the real
scalar and its lower bound. The result concerns eigenrows in the Hilbert
space. It makes no assertion about the number of distinct exponents in the
constant term of a representative.
