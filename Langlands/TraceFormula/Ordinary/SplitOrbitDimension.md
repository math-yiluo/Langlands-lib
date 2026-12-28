# Bounding exponent lists by the dimension of the split orbit

`SplitOrbitBound fam J d ψ` means that the complex span of the translates
of $\psi$ by the positive split component of $P_J$ is finite dimensional
of dimension at most $d$. Both clauses are needed because `Module.finrank`
alone does not distinguish the zero space from infinite-dimensional spaces.

`SplitOrbitBound.degree` concerns a vector $\varphi$ in this span with a
single raw exponent $\lambda$. The span is stable under positive split
translation by `splitComponentOrbitSpan_le_of_mem`. By
`mem_jointGenEigenspace_of_hasUnnormalizedExponent` the vector is a joint
generalized eigenvector. Apply
`pow_eq_zero_of_mem_jointGenEigenspace_of_finrank_le` with the bound $d+1$.
For every split element the corresponding translation minus the character
value, raised to this power, kills $\varphi$. The finite difference result
`hasPolynomialOrbit_of_exponentDifference_pow_apply_eq_zero` gives degree
at most $d$.

`SplitOrbitBound.components` starts from a finite decomposition of $\psi$
indexed by distinct normalized parameters. By
`exponentComponent_mem_splitComponentOrbitSpan` every component belongs to
the orbit span. Adding the half-modulus parameter to every index gives
distinct raw exponents, so `iSupIndep_unnormalizedCharacterEigenspace`
implies linear independence of the nonzero components. There are therefore
at most $d$ of them. The degree bound applies to every component, including
any zero terms.
