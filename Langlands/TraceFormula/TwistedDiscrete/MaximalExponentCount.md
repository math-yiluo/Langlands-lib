# Counting exponents on maximal parabolics

`HasJointExponentBound` gives a sufficient condition for the maximal parabolic input of `canonicalTraceClass_of_maximal_modes`. It is a bound on the normalized scalar **exponents and their multiplicities**, uniform over adelic base points and represented low discrete eigenrows at a fixed level. No vanishing of lower constant terms is imposed.

For the constant term $\psi$ along $Q$ and a point $g$, `corootLineProfile` takes the value

$$
\sqrt{\delta_Q(c)}\,\psi(z_Q(c)g), \qquad c_j=t\ \text{for all } j,
$$

with the coordinate density and adelic point from `relativeHeightModes`. In particular the rates refer to the exponential $e^{tz}$ **after** normalization by the square root of the density. An `IsRateExpansion` presents this function as a finite sum of $e^{tz}p_z(t)$ with nonzero complex polynomials and distinct rates. `RepresentsEigenrow.rateExpansion` derives existence at each point from `RepresentsEigenrow.relative_modes` under its Iwasawa and Levi compactness hypotheses. `exists_rateExpansion` restricts the polynomial factors to the line by `PolyExpLimit.exists_line_poly`, sums polynomials in each fiber of the rate map, and removes zero sums.

For $R\ge1$, the joint bound requires a common finite set $S$ of allowed rates and bounds $d_z$ for the polynomial degrees, with

$$
\sum_{z\in S}(d_z+1) \le C R^k.
$$

Individual expansions for eigenvalues $|s|\le R$ may use any subset of $S$. The constants $C\ge0$ and $k\in\mathbb N$ must work for all $R$. The existence argument for individual expansions does not establish this uniform estimate.

`exists_rateSpace` spans the functions $e^{y z} y^j$ for $z\in S$ and $0\le j\le d_z$ along an arbitrary real coordinate $y$. Polynomial evaluation gives membership, and the cardinality of this dependent index set gives the dimension bound. `HasJointExponentBound.modes` uses evaluation at the unique chart index as $y$. Every coordinate vector in that chart is constant, so all generators of the full scalar space are recovered. `HasJointExponentBound.maximal` checks that omitting a simple root leaves precisely that one index, and concludes `HasJointHeightModes` with the same constants. This is an internal dimension estimate derived from the polynomial exponential description of constant terms and the coroot parametrization.
