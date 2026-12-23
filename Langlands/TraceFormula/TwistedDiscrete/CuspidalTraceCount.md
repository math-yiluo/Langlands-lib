# Polynomial counting on the canonical cuspidal subspace

For a connected reductive group over a number field, let $S$ be the canonical almost-everywhere cuspidal subspace of the quotient $L^2$ space. Fix a compact open level $U$ at the finite adeles and a finite family spanning the tangent space at infinity. Project this family to the norm-one directions.

`exists_cuspidalEigenrowBound` gives constants $C\ge0$ and $b\in\mathbb N$ such that every finite orthonormal family of discrete smooth eigenrows in $S$ fixed at $U$, with absolute eigenvalue at most $R\ge1$ for the projected family, has cardinality at most $CR^b$. The index type is in the lowest universe. The same constants work for the ordinary action and the action of every normalized central twist `Datum` (in any fixed universe for its real parameter space). No compactness assumption on the quotient occurs. This estimate concerns only rows in $S$.

First `hasTraceClassTests_cuspidal` proves trace class of full adelic convolutions on $S$. Choose a splitting of the canonical split torus and apply `groupSchemeFullAEL2CuspidalSpectral` on the positive-torus quotient. The parabolic characterization used in defining the cuspidal spaces is `parabolicDynamic`. Conjugating the resulting operator by `fullAEL2CuspidalEquiv` preserves trace class by `isTraceClass_sandwich`. The inclusion of $S$ into the ambient space composed with this equivalence is a linear isometry. It commutes with the Bochner integral, and `fullAEL2CuspidalEquiv_rightAction` identifies the integrand with the ordinary right translate multiplied by the original test. This gives the exact ambient integral required by `HasTraceClassTests`.

`cuspidalConvolution` is the resulting continuous linear operator on $S$, chosen with that integral formula. `cuspidalConvolution_apply` identifies its values in the ambient space, which uniquely determine it, and `isTraceClass_cuspidalConvolution` gives trace class.

Apply `AgreesOnNormOne.exists_eigenrowBoundOn` to the ordinary action. For a central twist, `Datum.discreteEigenblock_le` places every counted eigenrow in the same ordinary eigenblock because all projected directions are norm-one and $U$ is compact. This last step preserves the constants.

The estimate is derived for the cuspidal contribution to spectral counting as used in Müller–Wakatsuki, Theorem 11.1, around (11.2). The proof uses trace class and smooth test estimates and makes no assertion about the residual contribution.
