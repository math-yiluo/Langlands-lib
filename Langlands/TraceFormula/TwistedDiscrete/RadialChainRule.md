# Differentiation along moving height paths

Let $u(t)$ be a family of functions on $A$ with a common finite set of
exponential rates and a common polynomial degree bound as in
`HasRadialFamily`. Take finitely many curves $\gamma_i$ through $g$ at zero,
and real $C^2$ increments $q_i$ vanishing at zero. Assume that each fixed
section $u(a)$ is $C^2$ along every curve.

`RadialPathBalance` for a function $f$ means that
$$
 \sum_i\big(q_i''(0) f(g)+2q_i'(0)(f\circ\gamma_i)'(0)\big)=0.
$$
In particular this holds if $\sum_i q_i''(0)=-2\rho$ and the gradient
pairing in the second term before multiplication by two is $\rho f(g)$.
If balance holds for all fixed sections and $\sum_i q_i'(0)^2=1$,
`HasRadialFamily.deriv_twice_paths` gives
$$
 \sum_i \left.\frac{d^2}{ds^2}u(t+q_i(s))(\gamma_i(s))\right|_{s=0}
 =\sum_i \left.\frac{d^2}{ds^2}u(t)(\gamma_i(s))\right|_{s=0}
   + \frac{d^2}{dt^2}u(t)(g).
$$

This is the chain rule needed to compare a translated function with its
fixed-height section. The proof first derives `HasRadialFamily.exists_samples`
from `finiteExponentialPolynomialSamples`. Composing coefficient recovery
with evaluation at $t$ gives interpolation weights $w_j(t)$ that are finite
sums of scalar exponential monomials, hence twice continuously differentiable.
They reconstruct $u(t)$ pointwise from the same finitely many sections
$u(a_j)$ at every argument. Apply the one-variable chain and product rules to
$w_j(t+q_i(s))u(a_j)(\gamma_i(s))$. Summing over $i$ cancels the terms in
$w_j'$ by balance and gives coefficient one on the radial second derivative.
Summing over $j$ reconstructs the three expressions above.
