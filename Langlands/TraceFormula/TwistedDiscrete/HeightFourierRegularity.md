# A height derivative criterion for Fourier regularity

The Fourier coefficient of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II, X.5.1, pp. 1204–1206, motivates the following analytic criterion for `Slice.FourierRegular` in `NormalizedSliceTrace`. The criterion is derived here from Euclidean Fourier estimates and the adelic product measure. It does not require a decomposition of the test into elementary tensors.

For a smooth complex function $φ$ on the finite-dimensional real inner product space $A$ with integrable derivative norms at all orders, put

$$ B_d(φ)=2^d\Big(\|φ\|_1+2^d\sum_{n=0}^d\int_A\|D^nφ(x)\|\,dx\Big). $$

`fourier_le_heightBound` bounds $|\widehat φ(p)|$ by $B_d(φ)(1+\|p\|)^{-d}$. It combines the elementary Fourier bound with Mathlib's `Real.pow_mul_norm_iteratedFDeriv_fourier_le` at Fourier derivative order zero. For a continuous family on $Y\times A$ with smooth rows and jointly integrable derivative norms, `integrable_partial_of_derivatives` uses $d=\dim A+1$. Fubini gives the estimates on almost every row and integrability of the first factor over $Y$. The second factor is integrable in $p$. The continuous Fourier integrand gives joint measurability after integration.

For an adelic test $f$, `Datum.heightDerivative` takes the norm of the derivative of order $n$ at zero of the determinant-normalized function $x\mapsto f(g\,\mathrm{lift}(x))$. The homomorphism property turns evaluation at a translated point into evaluation at a general height. The support of each derivative lies in the closed support of $f$ because the lifted path is continuous and the derivative vanishes where the row is locally zero.

`Slice.fourierRegular_of_derivatives` pulls the Haar integrals of these norms back by the measure-preserving splitting and applies the preceding estimate. Continuity of the test gives continuity at zero on every row. `Slice.fourierRegular_of_compact` deduces the same conclusion from compact support, continuity of the test and of all height derivative norms, and smoothness on the lifted paths. Neither result asserts trace class for the integrated operators.
