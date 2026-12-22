# Probability kernels at a fixed finite level

`hasFrameKernels_of_span` proves the kernel estimate used by `AgreesOnNormOne.exists_eigenrowBound`. It needs only a spanning family of directions at infinity and a compact open subgroup $U$ of the finite adelic group. This is an internal smoothing argument for polynomial counting in connection with Müller–Wakatsuki, Theorem 11.1, pp. 14–16.

For a set $S$ of infinite points, `levelBox U S` is the inverse image of $S\times U$ under the adelic splitting. Its full Haar measure for compact $S$ equals the Haar measure of $S$ times a fixed positive constant. `levelBox_mass` proves this using the Haar comparison factor of `AdelicGardingApproximation` and the finite Haar measure of $U$.

Choose smooth one-parameter groups with the given tangent vectors. At cutoff $R\ge 1$ use the parameter box of radius $\varepsilon/R$, with $0<\varepsilon\le 1/(4(n+1))$ for $n$ directions. The sum of the absolute times is at most $n\varepsilon/R$, so multiplying this by $\sqrt R$ gives at most $1/4$. By `exists_frameBox_mass` the interior contains a compact set of Haar measure at least $C R^{-m}$, where $m$ is the real dimension of the model at infinity. Taking its product with $U$ gives the corresponding lower bound on the full group up to the fixed positive factor.

`exists_probability_cutoff` takes a continuous function between zero and one that equals one on the compact set and has compact support in the prescribed open neighborhood. Dividing by the integral gives a probability density bounded by the reciprocal of the lower mass bound. The resulting sup norm grows at most as a constant times $R^m$. The closed supports all lie in the compact level box for the fixed radius $\varepsilon$.
