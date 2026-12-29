# Exponential expansions on one maximal face

Fix a maximal proper standard parabolic indexed by $S$. Let $B$ be the complex $L^2$ space for `leviCompactMeasure` on the norm-one Levi times the compact subgroup. Write $f_S$ for the constant term, $z_S$ for `maximalBoundaryPoint` and $\delta_S$ for `maximalFaceDensity`.

`HasMaximalBoundaryModes` describes a row of spectral value $s$. At each $t>0$, with $x=b+wt$, it requires the equality

$$
\sqrt{\delta_S(x)}\, f_S(z_S(x,y))
= \left(\sum_{q\in p}e^{-r(q)t}u(q)\right)(y)
$$

for almost every $y$. The exceptional set may depend on $t$. The sum is taken in $B$. The set $p$ is finite, $u$ vanishes off $p$, and the rates are positive. Every nonzero coefficient satisfies $s+r(q)^2=q$.

## From rows to a bound on pairings

`HasPolynomialFaceModes.of_boundary` assumes a common speed $w>0$, orthogonality of coefficients belonging to distinct thresholds even across rows, and a polynomial bound on their joint span. For each $R\ge1$, a single finite-dimensional space of dimension at most $K_0R^k$ must contain all coefficients of the rows with spectral size at most $R$.

For a finite selection of rows the proof takes the union of their threshold sets. `HasMaximalBoundaryModes.extend` shows that padding by zero leaves the sum unchanged. The inner product formula of `MaximalFaceIntegral` then identifies each pairing with the inner product of the two expansions. `HasBoundaryModePairing.of_expansion` in `RayBoundaryModes` incorporates an arbitrary positive scalar normalization and bounds the initial rank by the dimension of the common space. This argument uses the expansions and the span bound as hypotheses.
