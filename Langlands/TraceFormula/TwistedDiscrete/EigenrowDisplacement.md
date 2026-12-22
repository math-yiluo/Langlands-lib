# Displacement of smooth coefficient eigenrows

The polynomial count needed in the final summation of Müller–Wakatsuki, Theorem 11.1, can be approached by averaging over small neighbourhoods. This module derives the displacement estimate used in such an argument. It uses the actual coefficient equation for the shifted sum of squares, without assuming that the Hilbert-valued orbit is differentiable.

`DirectionalFlow` describes a smooth one-parameter subgroup $c$ with initial tangent $Y$. Closed matrix realization gives `exists_directionalFlow`, and the chain rule proves that projecting a flow under the infinite norm-one homomorphism gives a flow for the projected tangent.

Let $y$ be a unit `SmoothEigenrow` with scalar $s$ for a norm-preserving representation $\rho$ and directions $X_i$. Write $f(a)=\langle y,\rho(a)y\rangle$ on the infinite group. The real part has its maximum at $1$, so each $-\operatorname{Re} D_{X_i}^2 f(1)$ is nonnegative. Their sum is $\operatorname{Re}s-1$ by the eigenrow equation. In particular `SmoothEigenrow.energy_le` bounds each by that sum.

Take $|s|\le R$ and a flow $c$ for $X_i$. Let $r(t)=\operatorname{Re} f(c(t))$. The flow differentiation formula gives $r''(0)\ge 1-\operatorname{Re}s$. Thus $r(t)+Rt^2/2$ has zero derivative and strictly positive second derivative at zero. Its local minimum there gives

$$
\|\rho(c(t))y-y\|^2 = 2-2r(t) \le R t^2
$$

for sufficiently small $t$. Displacement is subadditive under multiplication because the action preserves norms. Subdivide any real $t$ into $m$ equal parts with $m$ large enough for the local bound to apply at $t/m$. Summation proves `SmoothEigenrow.displacement` with bound $\sqrt R\,|t|$ for every $t$. This step removes any dependence of the neighbourhood on the vector.
