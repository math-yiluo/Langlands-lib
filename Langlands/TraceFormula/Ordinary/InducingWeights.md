# Outside sums on relative twist spaces

This module constructs the coefficients on the inducing side in Arthur,
*A stable trace formula I. General expansions and asymptotic formulae*,
§3, pp. 41–46 and 48–49. In the notation of the discussion following
(3.12), the relevant sum for $M\subseteq N$ and a class $\rho$ discrete
at $M$ is

$$
\sum_c a_{\rm disc}^M(\rho\times c)\,r_M^N(c_\lambda).
$$

The labels refer to chosen lifts at $V$. Twisting both factors by the
same global height character leaves the norm-one class unchanged. The
formula evaluates the discrete coefficient at the original class and
the outside ratio at the relative parameter.

`GlobalLabels` specifies a discrete component and separating labels as
in `DiscreteLabels` for each represented Levi, identifying the central
datum, level and discrete local classes with those in the inducing
families. `discrete_expansion` transports the grouped series of
`DiscreteLabels` to these indices with the same estimate and local trace
hypotheses.

`OutsideData` takes the Euclidean root data, positive chambers, adjoint
weights, finite order of the required partial products, and continuous
additive identifications of the twist groups with the relative Euclidean
spaces. Their transported measures must be additive Haar measures. These
inputs must be realized with the root and measure normalizations of the
group in an application. `ratio` uses `OutsideRatios.Satake.r` on the
outside family of an actual global class. `term` multiplies it by the
corresponding `DiscreteData.aDisc`. `weight` sums over global classes
above a local class. Separation of labels counts each contributing
outside family once. For $M=N$ the ratio is one, and `weight_self`
recovers the collected discrete coefficient.

`integrable_term` uses the analytic estimate for each individual ratio
in vector coordinates, multiplies by a measurable rapidly decreasing
test, and transports the integral back to the twist group. For a
countable fibre, `integral_weight` proves integrability and interchange
of the sum and the integral assuming summability of the individual
integrals of norms. This additional estimate concerns variation over
outside labels and does not follow from the estimate at one label.
