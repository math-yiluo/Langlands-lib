# Cancellation in the fixed relative directions

Let \(a(x)\) be the adelic point of a relative split coordinate \(x\)
for a standard parabolic \(P_J\), with parabolic lift \(p(x)\).
`LeviCoordinates.splitMultiplier` is
\[
   d(x)=\mathrm{halfModulus}_J(p(x))^2.
\]
If \(w\) denotes the real value of `relativeSplitCoordinateDensity`,
`density_mul_splitMultiplier` proves \(w(x+v)d(x)=w(v)\) in \(\mathbb C\).
Indeed the inverse coordinate equivalence turns addition into multiplication
and the two maps defining the lift preserve multiplication. The half-modulus
is multiplicative and nonzero by the parameter power identities.
Now `relativePositiveDensity_toReal` gives the claimed cancellation.

For a function \(F\) on the adelic group, the single translation identity
\(F(a(x)g)=d(x)F(g)\) for all \(g\) suffices to equate the weighted
profiles at \(x+v\) and \(v\), at every choice of Levi and compact
coordinates. This is `weightedProfile_add_of_covariant`.

## Geometric application

Take \(x\) to be the image of the fixed relative coordinate \(y\) under
`splitSection`. The relative diagonal has the required multiplier by
`relativeDiagonal_fixedShift_mul`. Hence `fiberDiagonal_eq_zero_coord`
identifies the weighted diagonal at \((y,r)\) with its value at \((0,r)\)
for every complementary coordinate, norm-one Levi point and compact point
collected in \(r\). The hypotheses are a transporting action, a continuous
character trivial on the rational and canonical subgroups, a continuous
compactly supported test, and stability of the class set on each rational
parabolic under right multiplication by the twisted radical lattice.

Assume also rational twisted conjugacy stability and integrability at
the zero fixed coordinate with respect to `fiberMeasure`.
`relativeIntegral_of_integrable_fiber` applies `relativeIntegral_reduced`
to obtain integrability on the parabolic quotient and of `reducedDiagonal`,
and
\[
  \mathrm{relativeIntegral}(z,J,t)
   = c_J\int \mathrm{fiberDiagonal}(J,t,0,r)\,
          \mathrm{conjugationWeight}(J,z,k(r))\,d\mathrm{fiberMeasure}_J(r).
\]
The positive measure constant \(c_J\) is common to all tests, characters,
class sets, parameters and translates satisfying the hypotheses.
Convergence of the zero-coordinate integral is a separate analytic input.
