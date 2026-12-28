# Uniform trace estimates with bounded right factors

Let $\rho$ be an isometric adelic representation with almost everywhere strongly measurable orbits, $B$ the normalization datum, $f$ a compact test, and $W_j$ closed Hilbert subspaces. `boundedTest` is the compression to $W_j$ of the normalized frequency operator $\rho(B.\mathrm{test}(f,p))U$ for a bounded operator $U$ on the ambient Hilbert space. The factor need not preserve the subspaces.

Assume `EllipticRows` at a compact subgroup fixing $f$ on the left. `EllipticRows.boundedComparison` compares the rows with those for $g=\Delta^{2(b+1)} f$, using the frame and exponent $b$ of the given rows. The projection disappears from the inner product. A row orthogonal to the fixed vectors vanishes by left invariance. In every other row the scalar eigenvalue identity may be applied at the vector $Ux$ through the entire iteration. This gives the same spectral weights as for a unitary factor.

Choose a disintegration `S` and assume the lifted fixed heights act trivially. `Slice.integrable_boundedTest` uses Fourier regularity to prove integrability of the compressed matrix coefficients. For `EllipticRows.boundedTest_bound`, the frequency mass estimate on $g$ and $\|Ux\|\le\|U\|\|x\|$ give the row bound

$$
|\langle e_{ji},T_j(p)x\rangle|\le w_{ji}\,S.\mathrm{frequencyMass}(g,p)\,\|U\|\,\|x\|.
$$

The majorant for $g$ is integrable by adelic smoothness. `EllipticRows.exists_boundedTest_bound` chooses the spectral rows and the majorant before the bounded operator. In particular the trace estimates of `SpectralRowIntegral` are uniform on the operator unit ball.

This is a consequence of the normalized elliptic test identity, spectral counting and the integrable partial Fourier transform of compact adelic tests.
