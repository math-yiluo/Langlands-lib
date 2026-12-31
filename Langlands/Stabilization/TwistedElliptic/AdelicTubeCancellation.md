# Cancellation of one-place projection factors

`CompatibleSlices` is a local sufficient condition for transporting the
integration identity. For each of two source subgroups and their targets,
choose nondegenerate charts. Require that the source and target trace-density
ratios agree and that for every sufficiently small positive radius the chart
balls have the same kernel slice containing the identity.

`CompatibleSlices.integrates` applies to closed subgroups defined place by
place, equal away from the chosen place on each side. The second source must
be the inverse image of the second target. Haar proportionality gives a
nonnegative scalar $b$ for which the integration identity holds on the second
pair after scaling the source. Fix a common outside Haar measure for both
sources and another for both targets. `OnePlaceProduct.calibrated` turns the
two given tube comparisons into local ball comparisons in the chosen charts.

For small radii the balls have open images. Applying `LocalSlice.integral`
to a fixed compact outside identity neighborhood gives, in real masses,

$$
  x c = f y, \qquad b x' c = f y'.
$$

Here $x,x'$ are the source ball masses, $y,y'$ are the target ball masses,
$c$ is the positive outside mass, and $f$ is the common fibre factor at this
radius. The two ratios $x'/x$ and $y'/y$ have the same positive limit by
calibration. Thus their denominators are eventually nonzero. Cross
multiplication gives $b(x'/x)=y'/y$ without dividing by $f$. Uniqueness of
the limit forces $b=1$, proving the unscaled identity.
