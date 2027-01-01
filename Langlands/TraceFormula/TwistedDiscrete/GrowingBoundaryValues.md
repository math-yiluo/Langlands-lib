# Normalized constant terms for growing modes on a rank-one ray

This application of `RankOneSplitIntegral` gives the integral formulas of
`GrowingRay` from constant terms. The split into boundary and height
variables uses the same rank-one coordinates as `RankOneBoundaryValues`.

`HasRankOneRayProfile` asks for a locally bounded invariant representative
$f$ of an ambient vector under the canonical norm-one pullback. For each
$u>0$, at height $x=\omega_\alpha(T_0)+\omega_\alpha(v)u$, its minimal
constant term on `rankOneBoundaryPoint`, multiplied by
$k\sqrt{\delta(x)}$, must agree almost everywhere with the value $p(u)$
in the boundary $L^2$ space. The exceptional set may vary with $u$.

Assume that the simple relative roots form the singleton $\{\alpha\}$.
`exists_rankOneRayProfilePairing` chooses a base threshold ensuring
disjointness at every nonnegative position on a sufficiently high ray.
For one such Arthur projection ray let $c$ be the positive split-integral
constant. The affine change of variable from $x$ to $u$ supplies the
positive speed $\omega_\alpha(v)$. Taking
$k=\sqrt{c\,\omega_\alpha(v)}$ converts the weighted product of two
constant terms into the boundary inner product. For $0\le a\le 2$ the
pairing of the two tails at $a$ therefore equals

$$
\int_a^2 \langle p(u),p'(u)\rangle\,du
$$

when the second profile vanishes above two. The proof removes the rest
of the half-line by comparing indicators.

`exists_growingRayPairing` applies the same normalization to the cutoff
profiles paired with each other and to their shifted radial Laplacians
paired with the cutoff profiles. This gives `HasGrowingRayPairing`
whenever representatives with these normalized profiles exist. The proof
does not construct the representatives or assert their weak frame equations.
