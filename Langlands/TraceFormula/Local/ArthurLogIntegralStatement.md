# A power estimate for integrals of logarithmic weights

`ArthurLogIntegralStatement` concerns a split torus over a nonarchimedean
local field $F$ of characteristic zero. Fix a finite subset $R$ of a
finite dimensional real inner product space and a subspace $a$. Assign a
nonzero integral character to each nonzero restricted root. Let $I$ be the
set of resulting characters. Approach $1$ through `offRootWalls`, and
write $s(t)$ for the tuple of torus coordinates and their inverses and
$d(t)=\|s(t)-s(1)\|$.

For finite index sets $\Omega,\kappa,\iota$, take polynomial vectors
$P_\omega$ with $\kappa$ components and use the sup norms

$$
 W_\omega(t,x)=\big\|P_\omega\big(s(t),(c_\beta(t))_{\beta\in I},
 ((1-c_\beta(t))^{-1})_{\beta\in I},x\big)\big\|,
 \qquad c_\beta(t)=\beta(t)^{-1}.
$$

Fix additive Haar measure on $F^\iota$ and a compact subset $K$.
Assume `PositiveMass` for each $\omega$. Thus for some $0<c\le M$ and
$\delta>0$, the subset of $K$ where $c\le W_\omega(t,x)\le M$ has measure
at least $\delta$ for all sufficiently close admissible $t$. The bounds
may depend on $\omega$ and the subset may vary with $t$.

There is a single degree bound $D$ such that for every bounded measurable
compactly supported complex test $\varphi$ and complex polynomial $p$ in
the $\Omega$ variables, the integrand in

$$
 J(t)=\int \varphi(x)\,p\big((\log W_\omega(t,x))_{\omega\in\Omega}\big)\,dx
$$

is eventually integrable. The logarithm uses `Real.log`, including its
value zero at zero. There exists $g$ in the complex span of
`chartFunctions d D` agreeing eventually with $J$, with $J(t)\to g(1)$
and $|J(t)-g(1)|\le B d(t)^e$ eventually for some $B,e>0$.
The conclusion uses the chart value at $1$. Direct substitution of $1$
into the rational expression for $J$ need not give this value.

This is an auxiliary statement for the limit in Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.2 (2).
Arthur's *The local behaviour of weighted orbital integrals*, §6,
pp. 251–252, motivates the root denominators after the radical change of
variables. `ArthurConjugatorStatement` gives this form of dependence.
The estimate combines cancellation of wall denominators under the mass
hypothesis with logarithmic polynomial charts. Identifying a corrected
weight with such a polynomial and verifying the mass hypothesis require
separate geometric arguments.
