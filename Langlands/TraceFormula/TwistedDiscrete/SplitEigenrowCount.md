# Counting on the residual summand

`ResidualCount hG hs X` bounds the size of every finite orthonormal family of ordinary discrete eigenrows orthogonal to the canonical almost-everywhere cuspidal subspace. At each compact open finite level the bound is $C R^b$ for eigenvalues of norm at most $R$, with $R\ge 1$. The frame used for differentiation is the projection of $X$ to the norm-one tangent space. Membership in `discreteEigenblock` excludes the continuous spectrum.

This is a reduction of the spectral counting input for elliptic estimates of the kind used in Müller–Wakatsuki, Theorem 11.1, (11.1)–(11.2). It follows from Hilbert space dimension estimates and the cuspidal count in `CuspidalTraceCount`. The residual bound itself is a hypothesis.

## Orthogonal splitting

`EigenrowBoundOn.span` groups a finite family by its eigenvalues, chooses orthonormal bases of the finite spans within each group and joins them using orthogonality of distinct eigenblocks. The cardinal bound for the joined family bounds the dimension of the original span.

`EigenrowBoundOn.combine` projects onto a closed invariant subspace of the discrete part. Projection commutes with the action and preserves smooth eigenrows and level invariance. Both projected families therefore lie in the same eigenblocks as their original vectors. The sum of their span dimensions bounds the cardinality of the original orthonormal family. Taking the sum of the constants and the larger exponent gives a polynomial bound for the full family.

## Canonical quotient

`cuspidal_le_discretePart` uses the decomposition into closed irreducible subrepresentations in `canonicalFullAEL2CuspidalDiscreteDecomposition`. The cuspidal count and `ResidualCount` now give `ResidualCount.bounds`. The same level-dependent constants work for every normalized central twist by `Datum.discreteEigenblock_le`. For an adapted frame and compact subgroup, `ResidualCount.canonicalSpectrum` and `ResidualCount.countedSpectrum` use the density result in `NormOneSpectrum` to construct the ordinary and twisted counted spectra with the specified projected frame.
