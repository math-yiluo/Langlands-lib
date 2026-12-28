# Weighted orbital formula for a regular class

Fix the truncation data `D`, a based action `b` for $\theta$, preservation of
the pair, and transport of parabolics. For `s : Regular θ` let $d$ be its
rational point, $H=G(\mathbb A)^1$, $C$ its twisted centralizer in $H$,
and $\Delta=C\cap G(F)$. The function `Data.regularFlagOrbital` is
$$
 J_{s,M}(p)=\int_{C\backslash H}
 \left(\int_{\Delta\backslash C}\omega(c)w_p(d,cx)\,dc\right)
 \omega(x)\,\mathrm{average}(f)(x^{-1}d\theta(x))\,dx.
$$
Here $w_p$ is the signed sum `flagWeight`, and `M` supplies compatible
quotient measures for the fixed norm-one Haar and rational counting
measure. Such measures exist by `regularOrbitalMeasures`.

For a continuous unitary character trivial on rational points,
`centralizerFlagWeight_bound` uses Siegel reduction for the compact
orbit image of a compact family of representatives. Applying
`FlagReduction.centralizer_integrable` bounds the inner absolute integrals
uniformly on that family and in the character. This part works for any
rational point with compatible measures.

For $f$ in `tests F G` and $\omega$ also trivial on the canonical split
central subgroup, `integrated_regularFlagOrbital` gives a common depth
threshold for absolute convergence of the inner integral at **every**
representative, integrability of the resulting outer integrand, and equality
of $J_{s,M}(p)$ with `D.integrated` for the regular coarse class.
The proof combines `integrated_regularFlag` with `flagIntegral_eq_orbital`
and applies the inner estimate to singletons.

`regularFlagOrbital_continues` identifies the polynomial continuation with
the integrated kernel for all parameters. `regularFlagOrbital_polynomial_independent`
gives independence of `M` for that continuation. For each $t$,
`regularFlagOrbital_samples` chooses a step $h$ taking $t+(k+1)h$ into
the common chamber for every $k\ge 0$. Finite differences of the first
$1+\#\operatorname{Orbit}(b.\mathrm{perm})$ orbital samples recover the
integrated value at $t$, allowing a different `M` at each sample.
This uses `Truncation.extrapolate_eq` and the polynomial degree bound for
the regular class. The literal orbital integral at shallow parameters is
not asserted to equal its continuation. The formula uses the integrated
flag weight without an identification with a fine Levi weight.
