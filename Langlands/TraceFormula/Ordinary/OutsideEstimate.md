# The weighted integral for a complementary pair of Levi subgroups

J. Arthur, *A stable trace formula I. General expansions*
(`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`),
§3, Lemma 3.2, pp. 42–45, uses a double integral at the end of p. 44
to obtain (3.9) for the terms of the splitting formula. This module
proves the analytic step of that argument on finite-dimensional real
parameter spaces.

## Which parameter map occurs

Use inner products to represent the imaginary duals modulo the split
centre of the ambient group by vectors. With $a=\mathfrak a_M$,
$z=\mathfrak a_G$ and $b_j=\mathfrak a_{L_j}$ the relevant subspaces are

$$V=a\cap z^\perp,\qquad U=a\cap b_1^\perp,\qquad W=a\cap b_2^\perp.$$

The inclusion of $z$ in both $b_j$ gives $U,W\subseteq V$. In the
conventions of `Langlands.GMFamily.dCoeff`, $d_M^G(L_1,L_2)$ is
`measureFactor U W V`. By `measureFactor_ne_zero_iff` a nonzero value
means $U\cap W=0$ and $U+W=V$. The two quotient maps for the spectral
parameter are jointly the dual of addition. In these coordinates
`projectPair U W V` sends $x$ to $(p_Ux,p_Wx)$, using the two orthogonal
projections. No mutual orthogonality of $U$ and $W$ is required.
`projectPair_bijective` proves injectivity because a vector of $V$
orthogonal to both subspaces belongs to $V^\perp$. Surjectivity follows
by the dimension formula for a sum of subspaces.

## Estimate and proof

`AnalyticEstimate f` requires real analyticity everywhere on the given
axis together with

$$\int \frac{|f(x)|}{(1+\|x\|)^N}\,dx<\infty$$

for some natural $N$. This is the absolute-integrability interpretation
of (3.9), with any normalization of additive Haar measure by `weighted`.
Increasing $N$ preserves the bound, so finite sums and differences are
allowed. `of_polynomial` adds the dimension plus one to a pointwise
polynomial growth exponent. `integrable_mul` proves absolute integrability
of $fg$ for any almost everywhere strongly measurable $g$ for which
$|g(x)|(1+\|x\|)^n$ is bounded above for each natural $n$.

Suppose $f$ on $U$ and $g$ on $W$ satisfy the estimate with exponents
$m,n$. `AnalyticEstimate.project_mul` obtains it on $V$ for
$f(p_Ux)g(p_Wx)$. The weight of exponent $m+n$ is bounded by the product
of the two weights at the projections since both projections contract
norms. The product of the two integrable majorants is integrable on
$U\times W$. The continuous linear equivalence `projectPair` transports
Haar measure to a scalar multiple of product Haar measure, which suffices
for finiteness. Analyticity follows by composition and multiplication.
`estimate_summand` includes the determinant factor and needs the estimates
only in the nonzero case.

The assertions concern a single complementary pair and finite sums. They
do not supply the splitting identity for normalizing factors, the estimates
for global and local factors, or any bound uniform in the discrete label.
