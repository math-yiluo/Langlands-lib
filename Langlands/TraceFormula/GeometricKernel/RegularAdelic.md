# Regular terms on the full adelic orbit

Fix the truncation data, a twist fixing the pair with a transporting
based action, and a rational regular point $s$. Write $A=G(\mathbb A)$
and $B$ for the full twisted centralizer of $s$. Take `OrbitalMeasures`
for the norm-one group and `CentreMeasures` for the positive centre. Let
$\omega$ be a continuous character of $A$ trivial on rational points and
on the canonical positive centre. Assume `SplitRegular θ` for the
comparison with the full adelic orbit.

`regularWeightedIntegral` integrates `regularWeightedFunction` on
$B\backslash A$ against `fullOrbitMeasure` and multiplies by `jacobian θ`.
The weight includes the rational covolume. When $\omega$ restricts
trivially to $B$, the other factors at $x$ are $\omega(x)$ and the
average of $f$ along the fixed positive centre evaluated at
$x^{-1}s\theta(x)$. Otherwise the integrand is zero.
`integrated_regularWeighted_all` identifies this expression with the
continued regular term for every $f$ in `tests F G`, at every parameter
and in arbitrary rank. The outer integral converges absolutely.
`FlagMeasures.integrated_regularFullOrbital_all` separates the rational
covolume from the height integral in the same formula.

The analytic comparison works for any continuous compactly supported
function. On the norm-one orbit the deep convergence theorem for
`heightOrbitalFunction` applies. Multiplying by the positive covolume
recovers `flagOrbitalFunction`. Its pointwise finite-difference identity
from `RegularExtrapolation` gives integrability at an arbitrary parameter
by `integral_extrapolate`. Division by the covolume proves
`FlagMeasures.integrable_heightOrbitalFunction` without `SplitRegular` or
triviality of the character on the positive centre.

Apply this result to the absolute value of the input. Under the full
hypotheses, `fullOrbital_eq_of_integrable` now gives the comparison by
integration along the moving centre at the same parameter. For test
functions `integrated_regularFlagOrbital_all` then yields the stated
identity with the continued term.
