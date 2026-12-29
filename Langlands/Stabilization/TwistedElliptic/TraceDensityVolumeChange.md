# Change of the local volume coefficient

`TraceDensity.HasLinearScaling K ν mult` expresses the change of
additive measure on balls under continuous linear automorphisms \(L\).
The assumed multiplier is \(\|\det_K L\|^{\mathrm{mult}}\). This is a
condition on the parameter measure and the exponent of the field norm.

Let \(c,a\) be two charts on the same subgroup with a common parameter
space \(K^d\). Suppose they have volume coefficients \(b,b'\) for the
same parameter and subgroup measures as in `Chart.HasVolumeLimit`.
Assume ball control for both charts, the linear scaling condition, and
small ball expansion for maps fixing zero with derivative the identity.
Given a transition from \(c\) to \(a\) with differential \(L\) and one
in the reverse direction with differential \(L^{-1}\),
`Chart.HasVolumeLimit.change` proves
\[
 b=b'\,\|\det_K L\|^{\mathrm{mult}}.
\]
The subgroup has a second countable topology with an s-finite Borel
left Haar measure, and parameter space is proper with a Borel additive
Haar measure. The lemma `dimension_eq` allows one to identify the two
dimensions first when the transition gives an equivalence of parameter
spaces.

For the proof, the open embedding gives openness of chart images of
open subsets of the chart ball. Compactness of smaller closed balls
gives eventual finiteness of the image volumes. The uniform lower bound
of `TraceDensityLowerBound` applies to both charts. Write \(\varphi\)
for the transition from \(a\) to \(c\). Then
\(a(Lx)=c(\varphi(Lx))\) locally, and \(\varphi\circ L\) has derivative
the identity. Thus `BoundsOpenVolume.compare` gives
\(b'\|\det_K L\|^{\mathrm{mult}}\le b\). Apply the same argument with
charts reversed and multiply through by the forward factor. The
determinant of the composite is one, giving the other inequality.
