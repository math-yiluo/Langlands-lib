# Divergence from a compact modular integral

Let a unimodular group $G$ factor as $\iota(P)K$ for a closed embedding
$\iota$ and a compact subgroup $K$. Use the modular character $\Delta_P$
in Mathlib's convention. A real function $u$ of weight $\Delta_P$
satisfies $u(\iota(p)g)=\Delta_P(p)u(g)$.

`HasRightFlowDerivative c f d` requires continuous $f,d$ and
$\frac{d}{ds}f(g c(s))=d(g c(s))$ at every $g,s$. Write $Yf=d$.
For a continuous curve through the identity and a function $u$ of the
above weight, `HasRightFlowDerivative.integral_zero` gives
$$
 \int_K (Yu)(kx)\,dk=0
$$
for every $x$. Indeed `integral_compact_mul_right_modular` applies the
nonnegative compact factorization identity to the positive and negative
parts of $u$. This makes the integral of $u(kx c(s))$ constant. A uniform
bound for the derivative on $[-1,1]\times K$ permits differentiation at zero.

`divergence_eq_neg_of_modular` treats finitely many such curves with
derivatives $Y_i$. Let $b_i$ be left $P$-invariant and $W$ have weight
$\Delta_P$, with the indicated continuous flow derivatives. Suppose
$$
 W=\delta\Big(\sum_i Y_i b_i+a\Big),\qquad
 \sum_i b_iY_iW=aW,\qquad \delta>0.
$$
Then $\sum_i Y_i b_i=-a$ pointwise. The product rule gives
$\sum_i Y_i(b_i W)=\delta(\sum_i Y_i b_i+a)^2$. The left side is
continuous and integrates to zero on every $Kx$. Positivity of Haar
measure on open sets forces it to vanish on all of $Kx$, in particular
at $x$. This argument derives the divergence term needed for the radial
operator of a parabolic height from a first-order identity on a function
of modular weight. It requires no choice of coordinates on $P\backslash G$.
