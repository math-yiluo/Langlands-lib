# Regular signs on a component

These are internal determinant computations for the two averages of `RegularComparison`. The determinant test on a matrix is equivalent to the absence of nonzero fixed lattice vectors. On the finite reflection group `ChartWeyl.Data.sign_det` and `FixedRankSign.regular` therefore give the sign $(-1)^{\mathrm{rank}(T)}$ at every regular element.

For an additional finite-order chamber-preserving map $\theta$, the root sign of $w\theta$ is the sign of $w$ by multiplicativity. When the product has finite order and is regular, its determinant gives the full rank sign. Multiplying by the determinant of $\theta$ cancels its contribution on the left, since this determinant is an integer unit. The fixed rank formula of `FixedRankSign.sign` then gives the sign $(-1)^{\mathrm{rank}(X(T)^\theta)}$.
