# Fixed-level discrete trace norms

For a unitary action $\rho$ with measurable orbits, `testCompression` compresses the operator $\int f(g)\rho(g)\,dg$ to a closed subspace $W$. The measure is `Measure.haar` on the full adelic group. Here $f$ is a smooth compactly supported adelic test.

`FixedSpectrum.traceEstimate` assumes a spectral decomposition with polynomial counting on the level-fixed vectors in $D$, as in `FixedSpectrum`. Write $C,b$ for its constant and exponent and $\Delta=1-\sum_i X_i^2$ for `ellipticTest`. For $W\subseteq D$ invariant and $f$ left invariant at that level, the compression is trace class with

$$
\|P_W\rho(f)|_W\|_1 \le 2^{2b+1} C\,\|\Delta^{b+1} f\|_1.
$$

The estimate is uniform in $W$. `CountedDiscreteSpectrum.isTraceClass` applies it to invariant closed subspaces of the discrete part by choosing a compact open finite level of left invariance for the test.

## Derivation

This is an ordinary, zero-frequency application of the elliptic method of Müller–Wakatsuki, Theorem 11.1, (11.1)–(11.2). `FixedSpectrum.exists_basis` gives rows which annihilate the level-fixed output or have eigenvalue $s$ with $\operatorname{Re}(s)\ge 1$. On an active row, `Eigenrow.inner_ellipticTest` multiplies the coefficient by $s$ at each iteration. The norm of the differentiated operator is at most the integral of the absolute value of its test. Thus the row admits the weight $|s|^{-b-1}$ times that integral. Inactive rows get zero weight. `FixedSpectrum.count_orthonormal` gives counting with constant $C2^b$ for height $|s|$. The dyadic summation in `SpectralCounting.tsum_le` contributes the additional factor $2^{b+1}$. `traceNorm_le_of_rows` gives the bound in any Hilbert basis.
