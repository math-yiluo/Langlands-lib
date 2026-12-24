# Separating the parabolic integral for a change of parameter

Fix a stable standard parabolic indexed by $J$, a base parameter $t$ and
a displacement $X$. In the notation of `Ordinary.Truncation.Data`, let
$D_J(t,0,r)$ be the `fiberDiagonal` at zero in the orbit coordinates.
Under the transport, character, compact test and subset invariance
hypotheses of `integral_parameterIntegrand`, suppose $D_J(t,0,\cdot)$
is integrable for `fiberMeasure`. For **every** $X$ the integral of
`parameterIntegrand` over the norm-one group modulo the rational
parabolic converges absolutely and equals
$$
  c_J\,w_J(X)\int D_J(t,0,r)\,dr.
$$
Here $c_J$ is `parameterFactor`, the positive normalization furnished by
`LeviCoordinates.exists_weightedProfile_comparison`. It depends on the
coordinate and measure data. The weight $w_J$ is `displacementWeight`.

This is a consequence of splitting the real coroot coordinates in the
Levi integration formula. Rational invariance permits quotient integration.
The relative diagonal is invariant under the radical because the character
is trivial there, and the projected height is unchanged. Thus the weighted
profile comparison applies. In the split coordinates $(y,r)$ the cutoff
is `parameterCutoff` at $y$ by projection of heights. Its integral is
$w_J(X)$ by `integral_displacedGamma` at the identity. The weighted
diagonal is constant in $y$ by `fiberDiagonal_eq_zero_coord`. The
measure-preserving change of variables therefore reduces absolute
integrability to integrability of a product on separate factors.
`integral_parameterProfile` evaluates this product, and the quotient
comparison restores $c_J$.
