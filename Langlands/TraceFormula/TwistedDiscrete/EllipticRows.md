# Counted elliptic rows and absolute sums over labels

`EllipticRows` encodes spectral hypotheses for an isometric representation $\rho$ on $E$ with almost everywhere strongly measurable orbits, selected complete subspaces $W_j$, and a compact subgroup $K$ fixing the test on the left. It uses the following data.

* There is a finite family of directions in the infinite adelic group and an orthonormal Hilbert basis $(e_{ji})_i$ of each $W_j$.
* The row heights $D_{ji}\ge 1$ and masses $m_{ji}\ge 0$ satisfy `SpectralCounting` with constant $C$ and exponent $b$ across **all** labels and basis vectors.
* Each $e_{ji}$ is orthogonal in $E$ to all $K$-fixed vectors, or $m_{ji}\ge 1$ and at every frequency $p$ the row satisfies `Eigenrow` for the height twist with eigenvalue $s$ such that $D_{ji}\le 4|s|^2$. The eigenvalue may vary with $p$.

The model for these hypotheses is Müller–Wakatsuki, *On the absolute convergence of the spectral side of the twisted trace formula*, arXiv:2607.18870v3, proof of Theorem 11.1, especially (11.1) and the summation of (11.2). This module derives consequences for compactly supported tests. It does not prove a counting theorem for automorphic multiplicities or identify a Casimir spectrum. The choice of labels matters because repeated representatives can increase the counting function.

## Uniformity in frequency and in the right factor

For the normalized datum $B$, consider the compression to $W_j$ of $\rho(B.\mathrm{test}(f,p))U$ with any fixed unitary $U$. The scalar normalization includes the phase at the twisted origin and one inverse central determinant. In a matrix entry with first vector $e_{ji}$ the projection disappears. `normalized_integral_fixed` uses the vanishing of the character logarithm on $K$ and the left translation identity for integrated actions. Hence the first kind of row contributes zero. For the other rows `Eigenrow.inner_ellipticTest` gives multiplication by $s$ when replacing $f$ by $\Delta f$, with $\Delta$ as in `EllipticTest`. This argument needs no commutation of $U$ with differentiation or with the projection.

Set $k=b+1$. `EllipticRows.comparison` applies `SpectralCounting.rows_comparison_iterate` to dominate each row in absolute value by the corresponding row for $\Delta^{2k}f$ multiplied by $4^k m_{ji}/D_{ji}^k$. The auxiliary test is independent of $p$ and $j$.

## Integrated bounds

Assume $\rho$ is trivial on the lifted fixed heights. `EllipticRows.traceNormEstimate` applies `Slice.traceNormEstimate_of_rows` to the original and differentiated tests. Both have the required partial Fourier regularity by compact support and adelic smoothness. The result gives pointwise trace class, measurable traces and integrable trace norm majorants with summable integrals across $j$.

`SpectralRows.absoluteTraces` uses the trace expansion in the chosen basis and sums the bounds on its diagonal. `EllipticRows.absoluteTraces` uses the integrable frequency mass of $\Delta^{2k}f$ for that bound. Finally `labelTraceBound_of_ellipticRows` applies these results to the main action and the inducing actions, taking the actual transfer and zero-parameter intertwining operators in the proper terms. The fixed-height triviality for the main action follows from preservation of the canonical split centre. It is assumed for the inducing actions. The finite virtual sum with its proper coefficients then satisfies `LabelTraceBound` before restriction to a radius.
