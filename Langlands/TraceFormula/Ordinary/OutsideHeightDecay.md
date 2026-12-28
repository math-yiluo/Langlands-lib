# Decay of height twists against a bounded coefficient

Arthur's weighted integrability estimate for the outside factors in
*A stable trace formula I. General expansions*, §3, Lemma 3.2, is useful
when the other factor in the integral decreases rapidly. This module
derives such decay for a scalar integral on the full adelic group. It
uses the ordinary height coordinates of `Normalized` and the derivative
estimates of `HeightFourierRegularity` and `SmoothHeightLift`.

Take a connected reductive group over a number field with the indicated
affineness, finite type and smoothness hypotheses. Write $H(g)$ for its
character logarithm in finite-dimensional real inner product coordinates
$e$. With the chosen adelic Haar measure, `heightPairing` is

$$
\int e^{-2\pi i\langle H(g),p\rangle} f(g)m(g)\,dg.
$$

`BoundedCoefficient` requires $m$ continuous, of norm at most one, and
invariant under right multiplication by the canonical positive split
centre. For continuous $m,f$ the pairing is measurable in $p$ by joint
continuity of the integrand. For integrable $f$ and bounded coefficient
$m$, `heightPairing_eq` disintegrates the integral into ordinary height
slices. The split central lift adds its argument to the height and leaves
$m$ unchanged. Fubini thus gives the integral on the zero fibre of the
partial Fourier transform times $m$.

For a smooth compactly supported adelic test, `heightPairing_decay` bounds
the norm of the pairing times $(1+\|p\|)^n$ by one constant for each $n$,
uniformly over these $m$. The norms of all height derivatives are
continuous and compactly supported. Pulling back along the measure
preserving product map and applying Fubini gives integrability of the
derivatives on almost every row, simultaneously for all orders, and
integrability of `heightBound` over the fibre. Integrating
`fourier_le_heightBound` gives the asserted constant. This argument
allows general smooth compactly supported tests without a factorization
assumption.

For a measurable frequency map $j$ with
$1+\|x\|\le c(1+\|j(x)\|)$ and $c\ge0$, `integrable_heightPairing`
transfers this bound to $x$ and applies `AnalyticEstimate.integrable_mul`.
The product of the pairing at $j(x)$ with any outside coefficient having
that estimate is absolutely integrable for any additive Haar measure.
The conclusion concerns the scalar pairing and a single estimated
coefficient. It does not bound a sum of traces over the spectrum.
