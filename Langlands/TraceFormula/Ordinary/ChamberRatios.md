# Smooth representatives of the outside ratios

The scalar comparison on p. 48 of Arthur, *A Stable Trace Formula I*,
§3, uses the outside limit for each intermediate Levi. Here we derive
simultaneous face limits from the partial $L$-function model of
`OutsideRatios`. The normalized factors are the half-shift ratios in
the two signs of each root, with the negative factor given by complex
conjugation.

`Representative R a c p` is a smooth family that agrees with $c$ for
every chamber index on one neighborhood of zero and has face limits
$p(U)$ indexed by Levi spaces $U$. `representative_of_analytic` assumes
analyticity at the origin for each parabolic, agreement on adjacent
walls and the specified face limits for $c$. It chooses a closed ball
on which all the finitely many chamber functions are analytic and
multiplies the family by a single smooth bump supported there. The bump
is one near zero, so all face sums are eventually unchanged along the
approach through regular directions. `Representative.mul_limit` gives
the same conclusion for the weighted limit of a product with an
arbitrary second family.

For a root set $R$, a Levi space $a$, a positive chamber $P$ and a
Levi space $L\le a$ in the model, `partial_representative` applies this
construction to the subsystem at $L$. It assumes finite order for the
partial $L$-functions on $P$ and a parameter $x\in a\cap L^\perp$
regular in every active root coordinate. Each shifted factor is analytic
at zero by regularity. On a common wall, every factor whose sign may
change has argument zero and value one. `OutsideRatios.family_limits`
gives the limits for the raw coefficients. For every intermediate space
$U$, the projection to $a\cap U^\perp$ remains regular, so
`OutsideRatios.extends_partial` identifies the limit with the continued
coefficient `partialCoefficient` evaluated there.
