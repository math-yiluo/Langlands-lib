# Recovering radial coefficients from an equation on a half-line

For a finite family of distinct complex rates \(r_j\), write
\[
 E(p)(t)=\sum_j e^{-r_jt}p_j(t).
\]
`radialExpansion_coefficients` assumes \(E(a)=sE(b)+E(b)''\) for all sufficiently large real \(t\). Then for every \(j,k\), with \(a_{jk}=k![t^k]a_j\) and the same convention for \(b\),
\[
 a_{jk}=(s+r_j^2)b_{jk}-2r_j b_{j,k+1}+b_{j,k+2}.
\]
The scalar \(s\) may be complex. This is the coefficient comparison needed when \(a\) is obtained by applying an elliptic operator to the angular functions in a radial expansion.

`deriv_radialExpansion` differentiates each term as a complex function restricted to the real line. After the exponential is removed, one differentiation acts by `radialDerivative`, sending \(p\) to \(p'-rp\). Two applications give a polynomial residual for each rate. Their exponential sum vanishes on a half-line. `radialExpansion_unique` specializes `eq_zero_of_eventually_hasSum_exponentialPolynomial_zero` to a finite index type, using the maximum of the polynomial degrees as a common bound. Thus every residual polynomial vanishes. Taking `factorialCoeff` turns ordinary polynomial differentiation into a shift by one and gives the displayed equation.

`radialExpansion` writes the sum directly with coefficients of \(t^k/k!\), up to individual degrees \(N_j\). The evaluation and coefficient formulas for `radialPolynomial` give `radialExpansion.recurrence` for arrays extended by zero past these degrees. No differential equation for any one summand is required as an input.
