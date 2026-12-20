# Summing spectral bounds in independent coordinates

`Langlands.TraceFormula.TwistedDiscrete.SpectralProductBoundStatement` states an analytic step in the proof of Müller and Wakatsuki, [arXiv 2607.18870v3](https://arxiv.org/abs/2607.18870v3), Theorem 11.1, printed pp. 14–16, especially (11.1) and (11.2). The step takes place **after** passing to independent coordinates on the imaginary dual of the twisted height quotient. In the application these coordinates pair the parameter with the projected basis coroots. The Jacobian, compact level and fixed test seminorm factors must be accounted for separately.

## Statement

Let $j$ range over a countable set of blocks. Write $D_j\ge1$ for the size parameter and $d_j\ge0$ for a weight, with $\sum_j d_j/D_j^a$ convergent. In the spectral application they come from the two Casimir eigenvalues and the multiplicity-weighted dimension. For $x\in\mathbb R^m$ with the sup norm assume
$$D_j+\|x\|^2\le C u_j(x),\qquad C>0.$$
Here $u_j$ models the squared absolute elliptic eigenvalue, with the change of norm absorbed in $C$. For each coordinate suppose $g_{ji}\ge0$ and
$$h_{ji}(t)=\frac{g_{ji}(t)}{(1+|t|)^{N_i}}\in L^1(\mathbb R),\qquad
\int h_{ji}\le B_i D_j^{b_i},\qquad B_i\ge0.$$
All exponents are natural numbers. Let $f_j$ take values in a real Banach space and be almost everywhere strongly measurable for Lebesgue product measure. Suppose almost everywhere
$$\|f_j(x)\|\le \frac{d_j}{u_j(x)^k}\prod_i g_{ji}(x_i),\qquad k\ge a+\sum_i b_i+\sum_i N_i.$$
Then each $f_j$ is integrable and
$$\int\|f_j\|\le (2C)^k\left(\prod_i B_i\right)\frac{d_j}{D_j^a}.$$
The norm integrals are summable, the norms are summable almost everywhere, and their sum is integrable. The integrals of $f_j$ sum to the integral of the pointwise series.

## Derivation of the constant

Both $D_j$ and $1+|x_i|$ are at most $2(D_j+\|x\|^2)\le 2Cu_j(x)$, since $|x_i|\le\|x\|\le 1+\|x\|^2$. The common upper bound is at least one, so
$$D_j^{a+\sum_i b_i}\prod_i(1+|x_i|)^{N_i}\le (2Cu_j(x))^k.$$
This sufficient exponent allows extra differentiation to avoid fractional powers. It gives the majorant $(2C)^k d_j D_j^{-a-\sum_i b_i}\prod_i h_{ji}(x_i)$. Its integral factors by the product measure formula, cancelling the growth $D_j^{\sum_i b_i}$. For $m=0$ the empty product has integral one. Comparison with the counting series and absolute convergence for Bochner integrals yield the series assertions.

The proposition assumes the counting, elliptic and one-variable estimates. It gives no pointwise bound for the sum on a prescribed null slice.
