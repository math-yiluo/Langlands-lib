# Absolute integrability along the split component

For a standard parabolic $P=MU$ in a standard family and an Iwasawa compact
subgroup $K$ for the minimal index, `splitDensityProfile` is the function
$$
x \longmapsto \delta(x) f(b(x)mk).
$$
Here $b(x)$ is the relative split point in coroot coordinates, $m$ belongs
to the norm-one Levi, $k\in K$, and $\delta$ is the inverse-modulus density
`relativeSplitCoordinateDensity` converted to a real number.

`integrable_splitDensityProfile` assumes that $f$ is measurable, left invariant
under $P(F)$ and $U(\mathbb A)$, and integrable on $P(F)\backslash G(\mathbb A)^1$.
For almost every $(m,k)$ with respect to `leviCompactMeasure`, the profile is
absolutely integrable for Lebesgue measure on the coroot coordinates.

This is an internal consequence of the shell-coordinate formula used in
`AdelicParabolicQuotientSplitIntegral`. The proof keeps the integrability
conclusion of `integral_parabolicQuotient_eq_shellCoordinates`, then uses
`integral_eq_integral_shellReorder` to put $(m,k)$ first. Fubini gives
integrability for almost every such pair and almost every unipotent
coordinate. The latter coordinate may be fixed because its measure on the
fundamental domain is a probability measure and $f$ is unipotent invariant.
The split coordinate chart preserves the measures with the modular density
included, up to a positive Haar scalar. Moving the density to the integrand
and cancelling the scalar proves the claim, including when the quotient
integral vanishes.
