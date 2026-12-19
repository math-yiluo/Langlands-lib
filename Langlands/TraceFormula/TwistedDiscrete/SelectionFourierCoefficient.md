# The Fourier coefficient at `X = 0` of the selected traces

Module `Langlands.TraceFormula.TwistedDiscrete.SelectionFourierCoefficient` proves, for a
group of the form $G^1\times\mathfrak a$ with $\mathfrak a$ a finite-dimensional real inner
product space and a norm-preserving representation trivial on $\mathfrak a$, that the Fourier
coefficient at $X$ of the twisted operators $\lambda\mapsto\pi_\lambda(f)$, and of their traces
on a closed subspace, is the operator (trace) of the slice $f(\cdot,X)$. At $X=0$ this is the
trace at $\lambda=0$ of a normalized test function.

## Source

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, printed
p. 1206 (`moeglin-waldspurger-2016-twisted-stabilization-2`). For $X\in\mathcal A_{\tilde G}$
the source defines
$$I_\nu(c^V,X,f_V)=\int_{\lambda\in i\mathcal A_{\tilde G}^*}d\lambda\;
\operatorname{tr}\pi_{\mathrm{disc},\nu,\lambda}(c^V)(f_V)\,e^{-\lambda(X)},$$
the Fourier coefficient of $\lambda\mapsto\operatorname{tr}\pi_{\mathrm{disc},\nu,\lambda}(c^V)$,
and the discrete part of the invariant trace formula is
$\bigoplus_{\nu,c^V}I_\nu(c^V,0,f_V)$: "on ne considère que les traces des représentations
restreintes à $\tilde G(F_V)\tilde K^V\cap G(\mathbb A)^1\tilde G(F)$". The module proves this
reading of the coefficient at $X=0$ (a trace of the restriction to $G^1$) in the model below.

## The model

$G$ is a group with a measure $\mu$ (s-finite), $V$ a finite-dimensional real inner product
space with Lebesgue measure (the space $\mathcal A_{\tilde G}$, written $\mathfrak a$ below), and
$\rho$ a norm-preserving representation of $G$ on a complex Hilbert space $H$ with almost
everywhere strongly measurable orbits (`hρ`, `hm`). A test function is an integrable
$f : G\times V\to\mathbb C$ for $\mu\times\mathrm{volume}$. With $e(t)=e^{2\pi i t}$
(`Real.fourierChar`):

- `heightFourier f p g` is the Fourier transform in the height variable,
  $\hat f(p,g)=\int_V e(-\langle a,p\rangle)f(g,a)\,da$ (`heightFourier_apply`), integrable in
  $g$ for every $p$ (`integrable_heightFourier`).
- `integratedOperator μ hρ hm f hf` is $\rho(f)=\int_G f(g)\rho(g)\,d\mu(g)$
  (`integratedOperator_apply`), the Library's `integratedIsometricAction` of `boundedAction ρ hρ`.
- `heightTwistedOperator μ hρ hm hf p` is $\pi_{\lambda_p}(f)=\rho(\hat f(p,\cdot))$
  (`heightTwistedOperator_apply`).

The section `ProductGroup` shows that `heightTwistedOperator` is the integrated operator of the
twisted representation on the product group. `heightCharacter G p` is the character
$\lambda_p(g,a)=e(-\langle a,p\rangle)$ of $G\times\mathfrak a$ ($\mathfrak a$ written
multiplicatively as `Multiplicative V`), `heightTrivialExtension ρ` extends $\rho$ trivially
along $\mathfrak a$, and `heightProductMeasure μ` is the image of $\mu\times\mathrm{volume}$
under the coordinates `heightCoordinates G`. Then

- `integratedOperator_heightCharacter`: for $F$ integrable on $G\times\mathfrak a$, the
  integrated operator of `characterTwist (heightTrivialExtension ρ) (heightCharacter G p)` (the
  twist $\pi\otimes\lambda_p$ of module `SelectionNormalization`) at $F$ equals
  `heightTwistedOperator` at $F$ read in coordinates.

So $\lambda_p$ corresponds to the source's $\lambda=-2\pi i\,p\in i\mathcal A^*$, and
$e^{-\lambda(X)}=e(\langle p,X\rangle)$. The Fourier transform with the kernel $e(\cdot)$ is
unitary for Lebesgue measure on $V$ and on its dual, so $dp$ is the measure dual to $da$.

## Statements

Operator level, applied to a vector $y\in H$:

- `integral_fourierChar_smul_heightTwistedOperator`: if
  $(g,p)\mapsto\hat f(p,g)$ is integrable on $G\times V$ (`hF`) and $f(g,\cdot)$ is continuous at
  $X$ for almost every $g$ (`hX`), then
  $\int_V e(\langle p,X\rangle)\,\pi_{\lambda_p}(f)y\,dp=\rho(f(\cdot,X))y$.
- `heightTwistedOperator_mul`: for a split test $h\otimes b$,
  $\pi_{\lambda_p}(h\otimes b)=\hat b(p)\,\rho(h)$.
- `integral_heightTwistedOperator_eq_normalized`: under `hF` and continuity at $0$, for any
  integrable $b$ on $V$ with $\int b=1$,
  $\int_V\pi_{\lambda_p}(f)y\,dp=\pi_{\lambda_0}(f(\cdot,0)\otimes b)y$;
  `heightTwistedOperator_normalized_zero` identifies the right side with
  $\rho(f(\cdot,0))$.

Trace level, on a closed subspace $W\subseteq H$ (for instance the closure of the selected
isotypic parts) with a countable Hilbert basis $(b_i)$ and a bounded operator $U$ (the twist),
writing $P_W A$ for `summandCompression W A`:

- `integral_fourierChar_mul_operatorTrace`: assume that every $P_W\pi_{\lambda_p}(f)U$ and
  $P_W\rho(f(\cdot,X))U$ is trace class (`hT`, `hTX`) and that
  $\sum_i\int_V|\langle b_i,\pi_{\lambda_p}(f)Ub_i\rangle|\,dp<\infty$ (`hsum`). Then
  $$\int_V e(\langle p,X\rangle)\operatorname{tr}(P_W\pi_{\lambda_p}(f)U)\,dp
  =\operatorname{tr}(P_W\rho(f(\cdot,X))U).$$
- `integral_operatorTrace_eq_normalized` ($X=0$): under the same hypotheses at $X=0$ and for
  $b$ with $\int b=1$,
  $$\int_V\operatorname{tr}(P_W\pi_{\lambda_p}(f)U)\,dp
  =\operatorname{tr}(P_W\pi_{\lambda_0}(f(\cdot,0)\otimes b)U).$$

So the coefficient at $X=0$ is absorbed into the normalized test $f^0=f(\cdot,0)\otimes b$:
it is the selected trace at $\lambda=0$ of $f^0$, which is the trace of $\rho$ on the slice
$f(\cdot,0)$, i.e. of the representation restricted to $G^1$. The scalar
$|\det(1-\theta)|^{-1}$ and the $\lambda$-shift of the selection are the other normalizations
of X.5.1; they are in the modules `SelectionNormalization` (`centralDeterminant`) and
`CanonicalSelectionShift` (`heightTwist`).

## Scope

- The hypotheses `hF`, `hX`, the trace-class hypotheses and `hsum` are kept as hypotheses;
  the module does not derive them from properties of the test function.
- The module works in the model $G^1\times\mathfrak a$. It does not identify the Library's
  canonical adelic group $G(\mathbb A)$, its measure and its $L^2$ with such a product.
- $W$ and $U$ are arbitrary; the module does not specialize them to the selected subspace and
  the twist of the canonical $L^2$.

## Proof

`integral_fourierChar_mul_heightFourier_ae` is Fourier inversion on $V$
(`Integrable.fourierInv_fourier_eq`) applied in each fibre $f(g,\cdot)$, for almost every $g$.
The operator identity follows by Fubini (`integral_integral_swap`) for the integrand
$(p,g)\mapsto e(\langle p,X\rangle)\hat f(p,g)\rho(g)y$, which is dominated by
$|\hat f(p,g)|\,\|y\|$ since $\rho$ preserves norms
(`integrable_weight_smul_heightFourier`). For traces, each trace is computed in the Hilbert
basis (`operatorTraceBasis`, `traceIn`): the diagonal coefficient of $P_WA$ at $b_i$ is
$\langle b_i,Ab_i\rangle$ (`inner_summandCompression`). The sum over $i$ and the integral over
$p$ are exchanged by `integral_tsum_of_summable_integral_norm` using `hsum`, and in each
coefficient the integral passes inside the inner product (`integral_inner`), where the
operator identity applies. The case $X=0$ uses $\hat b(0)=\int b=1$ (`fourier_zero`) and
`heightTwistedOperator_mul`. `integratedOperator_heightCharacter` changes variables along
`heightCoordinates G` (`integral_map_equiv`) and applies Fubini (`integral_prod`).
