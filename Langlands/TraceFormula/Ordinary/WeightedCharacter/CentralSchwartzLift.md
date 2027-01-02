# Lifting central Schwartz tests by minimum height

`CentralSchwartzLiftStatement` is a reduction from central tests to ordinary Schwartz tests. Use a closed central subgroup $Z$ of a second countable locally compact Hausdorff group $G$, a Haar measure $dz$ on $Z$ invariant on the right, and a continuous nonnegative height $\sigma$ with compact sublevel sets. Suppose $\sigma$ is bi-invariant under a compact open subgroup $K$. Write $\tau(g)=\inf_{z\in Z}\sigma(zg)$.

There is a bounded $K$-bi-invariant cutoff $c$ vanishing where $\sigma\ne\tau$, with absolutely convergent integral $\int_Z c(zg)\,dz=1$ for every $g$. For any spherical weight $\Xi$ and character $\zeta:Z\to\mathbb T$, multiplication by this same cutoff gives a continuous complex linear map
$$
 L:\mathcal C_{\Xi,\tau}(G,\zeta)\longrightarrow\mathcal C_{\Xi,\sigma}(G).
$$
The lift of a test of level $J$ has level $J\cap K$, and $\nu_r(Lf)\le B\nu_r(f)$ with one bound $B$ for all orders $r$. The character convention is $f(zg)=\zeta(z)^{-1}f(g)$, so the lift satisfies
$$
 \int_Z \zeta(z)(Lf)(zg)\,dz=f(g)
$$
with absolute convergence for every $g$.

This is derived from the attainment and invariance assertions of `CentralQuotientHeightStatement`. The set of central translates attaining the minimum is compact and contains a translate of $Z\cap K$. Normalizing its indicator gives the required cutoff. On the nonzero locus of the cutoff the two height factors in the seminorms coincide. This allows ordinary Schwartz estimates to be used with fixed central character.
