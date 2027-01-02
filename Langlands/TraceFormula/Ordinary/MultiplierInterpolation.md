# Interpolation from deep truncation parameters

Arthur, *The invariant trace formula. II. Global theory*, §6, proof of
Lemma 6.3, pp. 532–535, uses polynomial continuation to estimate the
cuspidal terms from their truncations in a sufficiently positive region.
This module isolates that step for the estimate invoked in *A stable
trace formula I. General expansions*, §3, Proposition 3.1.

`LabelPolynomials` takes a polynomial function of the truncation parameter
for each cuspidal label and norm-one test. Its degree is bounded by the
number $d$ of simple relative roots, and its value at the given origin
$x$ is the cuspidal term of the spectrum. Only these two conditions on the
polynomials enter the interpolation argument.

For a multiplier of support radius $N>0$, `Chamber.linear_samples` chooses
a step $h=(1+N)z$. The positive chamber direction can be scaled to give
$\alpha(z)\ge c+|\alpha(x)|$ simultaneously for all simple roots. Thus
$x+(n+1)h$, $0\le n\le d$, has depth at least $c(1+N)$ and seminorm at
most $b(1+N)$ with $b$ independent of $N$. In `sum_norm_extrapolate_le`
forward differencing at most doubles the bound for finite absolute sums.
Recovering the starting value by subtraction gives a loss of at most
$3^d$, independent of the step and of the finite set of labels.

`LabelPolynomials.envelope` uses a finite-dimensional real inner product
space with Borel measure structure and a group acting by linear isometries.
Assume common local finiteness of the radii of the contributing selected
labels on the specified family of lifts. For a nonnegative seminorm $p$ on
the truncation space assume the bound

$$\sum_{i\in s}|J_i^T(u(g))|\le (1+p(T))^m C e^{kN}U$$

at all parameters of depth at least $c(1+N)$, for every finite set $s$ of
selected labels above a positive cutoff and every positive upper bound
$U$ for the transform on the corresponding Hermitian tail of width $r$.
Here $c,C,r\ge0$, $k>0$ and $m$ is a natural number. The family $u$
assigns a norm-one test to each multiplier. At the sample points,
$(1+p(T))^m\le (1+b)^m e^{mN}$. Applying the extrapolation estimate
produces a `LabelEnvelope` at the origin with constant $3^d(1+b)^m C$,
growth exponent $k+m$, and unchanged strip width. The input bound on deep
parameters and the polynomial realization remain hypotheses.
