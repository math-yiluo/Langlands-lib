# Absolute integrability on rational parabolic quotients

For a twisted upper index $J$, `Adelic.bandOnQuotient` evaluates the
[band restriction](BandBound.md) of the relative diagonal at representatives
of $P_J(F)\backslash G(\mathbb A)^1$. The quotient measure comes from the
same Haar measure on the norm-one group as for the rational quotient.
The band requires each orbit weight of the projected fixed component of
$H_0(x)-p$ to have absolute value at most $L$.

`integrable_bandOnQuotient` gives absolute integrability for every
$L\ge 0$. The same threshold on the simple root values of $p$ works for
all widths, parabolics, test functions, characters and class sets in the
theorem. This uses the fixed-pair and transport hypotheses, an Iwasawa
compact with compatible Siegel covering and the relative Siegel partition.
The test function is adelic, the continuous unitary character is trivial
on rational points and the canonical split subgroup, and the class set
is stable under rational twisted conjugacy and right multiplication by
the twisted rational radical on each parabolic.

## Unfolding the absolute value

The height inequalities give a measurable band by continuity and finite
intersection. The relative diagonal and the band condition are invariant
under the rational upper parabolic. For such invariant measurable functions,
`integrable_of_periodization_bound` obtains integrability from a uniform
finite bound on the sum of absolute values over $P_J(F)\backslash G(F)$.
Indeed, the rational representatives translate a fundamental domain for
$G(F)$ to form one for $P_J(F)$. Unfolding the nonnegative integral gives
the integral of that sum over the first domain. Its volume is finite by
reductivity. Apply this argument to `bandBound`.

## Translated cutoffs

`relativeIntegrand_bound` proves that a single band dominates the absolute
value of the [translated integrand](RelativeIntegral.md) for all translations
in a given compact set. The height displacement is bounded in the size
used by `gamma_projected_bound`. On the support of the signed cutoff this
gives a bound for each projected orbit weight. The sum of the absolute
values of these finitely many bounds is an admissible width. The cutoff
itself has norm at most one by its product formula, since each factor is
a difference of two indicators.

For `integrable_relativeIntegrand`, take a singleton set of translations.
Measurability descends by parabolic invariance. Domination then gives
absolute integrability on the parabolic quotient for every translation,
with the same positivity threshold as for the bands.
