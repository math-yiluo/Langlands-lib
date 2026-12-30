# Trace densities relative to a given measure

To compare many local subgroups of a fixed ambient group, choose a
reference subgroup $D$ with a measure $\mu$. For a matrix map $M$ and
local exponent $p$, `Against M p m μ` asks for a pair of nondegenerate
trace charts of equal dimension on the group carrying $m$ and on $D$.
It also asks that every such pair be calibrated in the sense of
[TraceDensityCalibration](TraceDensityCalibration.md). Thus the limiting
quotient of chart masses agrees with the quotient of trace densities.

## Cancellation

`Against.compare` compares two groups calibrated against the same
$(D,\mu)$. A transition on $D$ identifies the dimensions of the two
witnesses. A second transition on the first group identifies this
dimension with that of any proposed comparison. We can therefore use
one chart on $D$ for both calibrations. Write $u_r,v_r,a_r$ for the
real masses of the two charts and this reference chart on the ball of
radius $r$. The quotient $v_r/a_r$ has positive limit, so $a_r$ is
eventually nonzero. The limit of
$$\frac{u_r/a_r}{v_r/a_r}=\frac{u_r}{v_r}$$
is the quotient of the two densities since the reference density also
cancels. `Against.ratio` and `Against.limit` express existence and the
limiting formula in terms of `LocalRatio` and the chart tubes at the
identity.

## A simultaneous choice

`HasCommonCharts.against` fixes a Haar measure on $D$. In one matrix
representation the two charts give strict local products and hence a
calibration by scaling a Haar measure on the first group. The charts
from [TraceDensityCommon](TraceDensityCommon.md) use the same parameters
and tangent comparison matrix for every other representation under
consideration. `Calibrated.of_params` transfers the calibration to those
charts, and `Calibrated.change` extends it to every nondegenerate chart
pair in each representation. The reference measure stays fixed throughout.
