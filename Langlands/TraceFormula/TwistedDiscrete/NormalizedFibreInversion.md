# Normalized trace inversion on all fixed-height fibres

For a normalized datum $B$ and matching disintegration $S$, the height $X$ fibre is obtained by translating the zero fibre by the fixed central lift of $X$. For a compact adelic test $f$ the restriction $g\mapsto B.\mathrm{splitTest}(f,(g,X))$ is integrable for every $X$. Indeed the split function is continuous and its partial Fourier transform is integrable by adelic smoothness. Thus the slice integration theorem applies at each height.

Suppose $\rho$ is isometric with almost everywhere strongly measurable orbits and trivial on the lifted fixed heights. Given a bounded operator $U$ and closed subspaces $W_j$, `Slice.fibreTest` integrates the restriction against $\rho(g)$ with measure $S$, composes on the right with $U$ and compresses to $W_j$. Denote this operator by $Z_j(X)$ and write $T_j(p)$ for `boundedTest` with the same data. The determinant occurs once in the split test, and the height in the frequency operator includes the shift by the twisted origin.

`Slice.inner_fibreTest` applies vector Fourier inversion to $Ux$, then pairs against another vector in $W_j$. Symmetry of the real inner product gives the phase used in `coefficient`.

## Estimates and inversion

`EllipticRows.uniformFibreEstimate` proves `UniformFibreEstimate` when a compact subgroup fixes $f$ on the left and the corresponding elliptic rows are available. It gives nonnegative summable label weights $c_j$ and a nonnegative integrable majorant $g$ independent of $U$ such that

$$
\|T_j(p)\|_1\le c_j g(p)\|U\|,\qquad
\|Z_j(X)\|_1\le c_j\Big(\int g\Big)\|U\|.
$$

Both operators are trace class everywhere. The frequency traces have summable absolute integrals over labels and

$$
\int e^{2\pi i\langle X,p\rangle}\operatorname{tr} T_j(p)\,dp
=\operatorname{tr} Z_j(X).
$$

The proof takes $c_j$ to be the total spectral row weight in label $j$ from `EllipticRows.exists_boundedTest_bound`. The matrix identity supplies the weak integral required by `SpectralRows.Bound.weakIntegral`. This gives the trace of the fibre and its bound using the same weights, without a separability hypothesis or a prior trace-class assumption on the fibre.
