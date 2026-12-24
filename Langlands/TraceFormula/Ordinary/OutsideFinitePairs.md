# Paired factors in the finite correction

When the excluded set in Arthur, *A stable trace formula I. General
expansions*, §3, (3.7)–(3.10), grows by a finite set $T$, the splitting
formula uses the continued coefficient of the factors in $T$.
This module derives a formula for that correction from `OutsideEuler`
and `OutsideUnordered`.

`PartialL.finiteEuler` takes the reciprocal of the product of the Euler
denominators over $T$, with a specified nonzero twist scale $k$.
Each denominator is entire of finite order. Their product is nonzero
on a punctured neighborhood of zero, hence its reciprocal is meromorphic
of finite order. If all the blocks have scale $k$, the ratio of its
values on the two shifted lines equals the product of the individual
ratios. Pairing its value at $z$ with the conjugate of its value at
$\bar z$ likewise gives the product of the paired local factors.

For a root system, a Levi space, a positive chamber and a Levi quotient,
`finiteCoefficient_eq_partial` equates the continued finite correction
with `partialCoefficient` formed from these finite Euler products,
allowing the scale to vary by root. On the intersection of the regular
domains, equality follows from the ratio calculation, its conjugate and
`raw_congr`. Density and continuity extend the equality to the full
quotient, including singular parameters.

`finiteCoefficient_paired_zero` compares two such corrections at zero
when their scales and paired factors agree at every positive root and
every place of $T$. The symmetric products agree, so
`PartialL.slope_eq_of_symmetric` identifies each slope at zero in the
polynomial for the coefficient. This comparison needs no information
about factors outside $T$.
