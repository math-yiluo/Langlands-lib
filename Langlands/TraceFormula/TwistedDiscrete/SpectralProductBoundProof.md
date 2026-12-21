# Integrating the spectral product estimate and summing the blocks

`Langlands.TraceFormula.TwistedDiscrete.spectralProductBound` proves
[`SpectralProductBoundStatement`](SpectralProductBoundStatement.md). It follows
that statement's scalar reduction in independent coordinates. The one-variable
integral estimates, the elliptic inequality and the summability of the counting
weights are hypotheses.

## A product majorant

Fix a block $j$ and write $D=D_j$, $d=d_j$ and $u=u_j(x)$. The elliptic
inequality $D+\|x\|^2\le Cu$, with $D\ge1$ and $C>0$, gives $u>0$.
In `spectral_majorant` the common bound $2Cu$ dominates $D$ and every
$1+|x_i|$. Indeed, $|x_i|\le\|x\|$ for the sup norm and
$2\|x\|\le 1+\|x\|^2$ by squaring $\|x\|-1$. Since $2Cu\ge1$, for
$p=a+\sum_i b_i$ the exponent hypothesis gives
$$
D^p\prod_i(1+|x_i|)^{N_i}
\le (2Cu)^{p+\sum_i N_i}\le (2C)^k u^k.
$$
Multiply by the nonnegative $d\prod_i g_{ji}(x_i)$ and divide by the
positive weights. Thus the assumed almost everywhere bound implies
$$
\|f_j(x)\|\le A\prod_i h_i(x_i),\qquad
A=\frac{(2C)^k d}{D^p},\qquad
h_i(t)=\frac{g_{ji}(t)}{(1+|t|)^{N_i}}.
$$
This argument allows zero values of $d$ and the $g_{ji}$.

## Integration and summation

`Integrable.fintype_prod` gives integrability of the product from that of
its factors. The almost everywhere strong measurability of $f_j$ now gives
integrability by `Integrable.mono'`. Integrating the bound and applying
`integral_fintype_prod_volume_eq_prod` yields
$$
\int\|f_j(x)\|\,dx \le A\prod_i\int h_i(t)\,dt
\le A\prod_i(B_iD^{b_i})
=(2C)^k\left(\prod_i B_i\right)\frac{d}{D^a}.
$$
The second inequality uses nonnegativity of all the integrals. In dimension
zero the product formula gives the empty product $1$ as the integral of the
constant function $1$ on the one-point coordinate space. The same cancellation
then applies with $p=a$.

Comparison with the summable counting weights $d_j/D_j^a$ gives
$\sum_j\int\|f_j\|<\infty$. Two lemmas in
`Langlands.Analysis.OperatorIdeals.KernelDiagonal` give the corresponding
pointwise and integral conclusions for the countable family.
`ae_summable_norm_of_summable_integral_norm` gives absolute summability
almost everywhere by Tonelli's theorem. Applying
`integrable_tsum_of_summable_integral_norm` to the real functions
$x\mapsto\|f_j(x)\|$ gives integrability of their sum, since taking a norm
again leaves each value unchanged. Finally,
`MeasureTheory.hasSum_integral_of_summable_integral_norm` gives convergence
of the series of Bochner integrals to $\int\sum_j f_j(x)\,dx$.
