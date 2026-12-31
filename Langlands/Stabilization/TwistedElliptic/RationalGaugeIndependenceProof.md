# Independence of the finite strip volume ratio

`rationalGaugeIndependence` proves
[RationalGaugeIndependenceStatement](RationalGaugeIndependence.md) for
arbitrary levels \(a,b\) of the same dimension on one connected reductive
group. It uses the product formula and two elementary cancellations.

## Keeping the rectangle fixed

Take the same rectangle \(K\) on both sides and let \(M_a,M_b\) denote
its adelic masses. Haar uniqueness writes the first adelic measure as a
scalar times the second. A rational fundamental domain for the second
is also one for the first by absolute continuity. Use the same character
basis and this domain in the two strip formulas. The scalar multiplying
the mass of the part of the domain in the strip also multiplies the mass
of \(K\). Thus `IsCovolume.scale_cross` gives
\(t_a M_b=t_b M_a\), where \(t_a,t_b\) are the strip masses.

All rectangle and slice masses are positive and finite, so the resulting
volume ratio is just the ratio of local products. By
[the change of gauge calculation](RationalGaugeChange.md) this is

\[
 \frac{\prod_{p\in s}|D_Y|_p^{1/2}}{\prod_{p\in s}|D_X|_p^{1/2}}
\]

for two nonzero rational Gram determinants. Both products tend to one
by `hasProd_gramFactor` in [TraceProductRescale](TraceProductRescale.md).
This proves `GaugeLevel.ratio_of_same_rectangle`.

## Changing the rectangle

Retain the measures and all representation data of \(a\) and replace
its rectangle by that of \(b\). The compact set
\(K_a\setminus\operatorname{int}K_b\) misses the identity. Each point
therefore has a nonidentity projection at some place. These open
conditions have a finite subcover, so every element of \(K_a\) trivial
at the finitely many selected places belongs to \(K_b\). Interchanging
the rectangles gives eventual equality of their restrictions to the
subgroups trivial on \(s\).

Choose a single family of complementary measures for the measures
of \(a\). The [rectangle mass formula](RationalGaugeRectangle.md) and
positivity of the local masses express either finite volume as the
strip mass divided by the mass of the corresponding restriction to the
complementary subgroup. Thus the replacement leaves the finite volume
unchanged for all sufficiently large \(s\). Applying the fixed rectangle
comparison now gives the result. No individual volume limit or
cohomological formula is assumed.
