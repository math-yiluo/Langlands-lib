# A right half-plane for the outside Euler product

This is a sufficient convergence criterion for the partial products used in Arthur, *A stable trace formula I. General expansions*, §3, pp. 42–45. Let $S$ be the set of included finite places and $q_v$ the absolute ideal norm. Suppose each local operator has dimension at most $n$ and every eigenvalue satisfies $|a|\le q_v^k$ for a common real $k$.

`eulerPolynomial_factors` uses the roots of the monic characteristic polynomial with multiplicity. Adjoining zeros gives a list of length $n$ without changing the Euler polynomial. Reversal of the characteristic polynomial then gives the product of $1-a_i X$. `BoundedSpectrum` records this factorization and the bound directly for Euler blocks.

For $\sigma=\Re s>1+k$, each $|a_i q_v^{-s}|$ is bounded by $q_v^{-(\sigma-k)}<1$. The latter is summable over $S$ by `HeckeEulerProduct.summable_absNorm_rpow`. For each of the finitely many indices, `HeckeEulerProduct.exists_hasProd_inv_one_sub` now gives convergence of the inverse factors to a nonzero value. Multiplying these products gives `BoundedSpectrum.converges`, including the case $n=0$. The conclusion `BoundedSpectrum.hasEulerProduct` applies to the function `eulerProduct` defined by the infinite product. It makes no assertion of analytic continuation.
