# Integrable and square-integrable weighted orbital transforms on split SL₂

Let $F$ be a locally compact nontrivially normed ultrametric field with
uniformizer $\pi$. Write $G=\mathrm{SL}_2(F)$ and $T$ for the diagonal torus.
Take Borel Haar measures $dg,dt$ with the unit subgroup of $T$ of mass one,
and a measure $dq$ on $G/T$ satisfying `IsWeilQuotient F dg dt dq`.
Let $w$ be a continuous real weight on $G/T$ with
$|w(q)|\le 1+\pi.\mathrm{scaledWidth}(q)$. This includes the two weights in
`SLTwoOrbitalPairing`, the constant one and the scaled width itself.

For $p=1$ or $2$, `orbitalTransform` is a continuous complex linear map
from `π.GroupSchwartz ζ`, with prescribed unitary character of the center,
to $L^p(T,dt;\mathbb C)$. By `orbitalTransform_ae` its value on $f$ is
represented by `singleOrbital dq w f`, namely

$$
 t\longmapsto |D(t)|_F^{1/2}\int_{G/T} f(xtx^{-1}) w(xT)\,dq(xT).
$$

Here the absolute value on the discriminant is normalized by the Haar
modulus. The pointwise expression uses the quotient section of
`splitConjugacy`. `integrable_singleOrbital` gives absolute integrability
of this representative on all of $T$.

## Derivation

The majorant is internal to the split orbital calculation. Put
$L(t)=|\mathrm{height}(t)|/\pi.\mathrm{step}$ and
$E(t)=\pi.\mathrm{orbitalLoss}(t)-1$. Then `orbitalEnvelope` is
$A(t)=(1+L(t))^{-2}+E(t)$. The reciprocal square is constant on the
height fiber of $\pi^n$ with value $(1+|n|)^{-2}$. Each fiber has mass
one by `measure_height_eq`, so summation over the integers proves
`integrable_length_decay`. The square of this nonnegative term is bounded
by the term itself. Adding the two estimates for $E$ from `SLTwoGapSquare`
gives `memLp_orbitalEnvelope` for both exponents.

At decay order two the bound from `SLTwoOrbitalDecay` involves
$(1+E(t))/(1+L(t))^2\le A(t)$. Hence the norm of the representative is at
most `π.groupSeminorm 5 f` times `orbitalBound dg` times $A(t)$.
Measurability follows from `measurable_singleOrbital` and the sigma
finiteness of $dq$. Domination gives membership in each $L^p$.
For additivity the quotient integrals converge absolutely at regular
points by `integrable_orbit_integrand`. At a zero of the eigenvalue gap
the common discriminant factor vanishes. Scalar multiplication passes
through the integral. Finally the same estimate bounds the $L^p$ norm
by a constant multiple of the continuous fifth seminorm, proving
continuity at zero and thus everywhere.
