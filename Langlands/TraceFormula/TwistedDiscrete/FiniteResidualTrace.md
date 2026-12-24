# Finite residual spectrum at each finite level

Let $G$ be a connected reductive group over a number field $F$. Work in the
canonical quotient $L^2(A_G G(F)\backslash G(\mathbb A))$ with the ordinary
right action. Write $D$ for its discrete subspace and $C$ for its closed
cuspidal subspace. `HasFiniteLevelResidual` asks that, for every compact open
$U\subset G(\mathbb A_f)$, the space $D^U\cap C^\perp$ lie in some
finite-dimensional complex subspace $S_U$. Its dimension may depend on $U$.
The hypothesis covers all vectors at that level, with no archimedean type
or spectral cutoff. `hasFiniteLevelResidual_of_span` allows a finite set of
spanning vectors as input.

This is a sufficient criterion derived from the counting equivalence in
`ResidualTraceClass`. Each residual family counted in `ResidualCount` is an
orthonormal family in $S_U$, since the discrete eigenblock enforces both
membership in $D$ and invariance by $U$. Lifting the family to $S_U$ preserves
orthonormality, so linear independence bounds its cardinality by
$\dim_{\mathbb C} S_U$. This gives exponent zero in the spectral radius for
every choice of frame. `HasFiniteLevelResidual.canonicalTraceClass` chooses a
compact subgroup at infinity and an adapted frame, then applies
`residualCount_iff_canonicalTraceClass`, which incorporates the separate
cuspidal estimate. The conclusion is trace class of every smooth compactly
supported test on the full discrete subspace. The criterion leaves the
finite-dimensionality hypothesis to be established for the group in question.
