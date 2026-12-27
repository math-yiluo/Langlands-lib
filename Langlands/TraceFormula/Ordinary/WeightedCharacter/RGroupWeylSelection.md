# Selecting eigenmap values at the origin

`RGroup.WeylSelectionStatement` is a sufficient criterion for selecting rows of several vectors simultaneously. Let $V$ be a finite-dimensional real normed space, $U$ an open neighborhood of zero, and $X$ and $Y_i$ finite-dimensional complex normed spaces, with $i$ in a finite set. Let $F_i(t):X\to Y_i$ be continuous families of complex-linear maps on $U$.

Suppose $T,P$ are smooth families of complex-linear operators on $X$, with smoothness taken over the reals. Assume $F_i T=\mu_i F_i$ for smooth complex functions $\mu_i$ and $F_iP=F_i$. At each parameter where all $\mu_i(t)$ are distinct assume that $P(t)$ sends vectors with equal rows to equal vectors.

Let $b_i$ be distinct real linear forms on $V$, with no three restricting to the same form on any linear hyperplane. For each $i\ne j$ assume there is a smooth function $c_{ij}$ on $U$ satisfying
\[
  \mathrm i(b_i-b_j)=c_{ij}(\mu_i-\mu_j).
\]
In particular equality of eigenvalues implies equality of the corresponding linear forms at that point.

Choose vectors $x_i\in X$. Whenever $x_i\ne x_j$, assume $(F_i(0),F_j(0)):X\to Y_i\times Y_j$ is onto. Then there exists **one** $y\in X$ with $F_i(0)y=F_i(0)x_i$ for every $i$.

This is a consequence of the interpolation criterion `WeylInterpolationStatement`. Take as denominator the product of the imaginary linear differences over ordered pairs of distinct indices. At a generic point of any wall, coincident eigenvalues occur in groups of size at most two. For rows with different prescriptions one can perturb a right inverse at the origin to lift both rows nearby. Prescribing one fixed vector on a class of indices and zero elsewhere is the case useful for separating classes of intertwining operators.
