# Ordinary regular orbital formula in arbitrary rank

Let $s$ be a regular rational point, $H=G(\mathbb A)^1$,
$C=H_s^\theta$ its twisted centralizer and $\Delta=C\cap G(F)$. With
trivial character and compatible `normOneOrbitalMeasures`, consider
$$
  \int_{C\backslash H}
  \left(\int_{\Delta\backslash C} W_p(cx)\,dc\right)
  f(x^{-1}s\theta(x))\,dx .
$$
Here $W_p$ is the signed flag sum `flagWeight`. `normOneWeightDensity`
specifies its inner integrand using a quotient representative. The
endomorphism of $H$ is an explicit argument for transport to the identity.
`normOneWeight_eq_integral` identifies the inner integral with
`normOneWeight`. The outer integrand is `normOneWeightedFunction`.

Assume the twist fixes the pair and the based action transports the
parabolic data. For $f$ in `restrictions F G`,
`restricted_regular_weighted` identifies the displayed integral with
`restrictedFunctional` on the regular class at every $p$. Compatible
measures exist, the inner integral converges absolutely for each $x$,
and the resulting outer integrand is absolutely integrable.
`restricted_regular_weighted_polynomial` bounds the degree in $p$ by the
number of twist orbits of simple roots.

`ordinary_regular_weighted` gives the formula for `valueOn` at the
ordinary truncation origin, with the identity endomorphism of $H$ and
the actual restriction of a test function. Neither result assumes a
rank bound or ellipticity.

The inner assertion follows from `integrable_regularFlagDensity`. For
the outer one apply `integrated_regularFlagOrbital_all` to `liftTest`,
factor the orbital integrand, and use `average_liftTest` to return to
$f$. The resulting identity transfers the degree bound from
`regularFlagOrbital_continues`. Finally `normOneTwist_refl`,
`restrictedFunctional_identity` and `normOneEvaluation_apply` give the
ordinary specialization.
