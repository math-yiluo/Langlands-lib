# Compactness on an orthogonal sum

For a bounded operator \(T\) on a complex Hilbert space and a family
\(V_i\) of subspaces, `largeBlocks T V δ` consists of indices for which
some \(x\in V_i\) satisfies \(\|Tx\|>\delta\|x\|\).

Suppose \(\delta>0\) and \(i\) is such an index. Assume \(T^*\) preserves
\(V_i\) and \(T(V_i)\subseteq S\subseteq V_i\) for a finite-dimensional
space \(S\). `exists_reproduced_of_largeBlock` finds a unit vector \(e\)
of \(S\) and a complex scalar \(c\) with \(|c|\leq 1/\delta^2\) and
\(cTT^*e=e\).

Indeed, set \(z=Tx\). Cauchy–Schwarz applied to
\(\langle T^*z,x\rangle=\langle z,z\rangle\) gives
\(\|T^*z\|>\delta\|z\|\). Thus the Rayleigh quotient of \(TT^*\) on
\(S\) exceeds \(\delta^2\) at \(z\). Maximize the quadratic form on the
sphere of radius \(\|z\|\) in \(S\). The extremum theorem for self-adjoint
operators gives an eigenvector. Normalize it and invert its eigenvalue.

`compact_of_finite_largeBlocks` assumes pairwise orthogonality, finite rank
and invariance on each \(V_i\), and finiteness of `largeBlocks` for every
positive threshold. It proves compactness of \(T\) restricted to any
subspace of the closed sum, with values in the ambient Hilbert space.
Project the output onto a finite-dimensional space containing the images
of all large blocks. The complementary projection kills those images.
On a finite sum, the squared norms of the remaining outputs add by
orthogonality before projection. Contractivity of the projection and
continuity give an operator norm error at most \(\delta\) on the closed
sum. The compact operators are closed in operator norm.
