# Local gauge measures

`exists_gauge_slices` supplies the local measures of
[a gauge level](RationalGaugeLevels.md) for a closed matrix representation
of a connected reductive group and a chosen rational Lie basis. Its
normalization comes from the local chart volume limit.

## Changing the parameters

Over a completion \(K\), take regular parameters at the identity and
write \(T\) for their tangent isomorphism. Extend the rational Lie basis
to \(K\) using `Lie.kernelBaseChangeBasis` and let \(B\) send the standard
basis to this extended basis. In `exists_chart_of_basis` the coordinate
change is \(T^{-1}B\). Its continuity gives a sufficiently small open
ball on which the new chart is an open embedding. The strict chain rule
and naturality of the matrix differential then give precisely the base
changes of the prescribed rational tangent matrices.

## Scaling Haar measure

The trace Gram determinant in the rational basis is nonzero by
`gramOf_det_ne_zero` and remains nonzero under the field embedding.
This permits the strict product estimate in the chart.
`Chart.exists_localGaugeMeasure` uses `ChartField.control` and
`Chart.exists_volumeLimit_of_control` to obtain a positive limit for
the ratio of Haar mass of the chart image to additive ball mass. Scaling
the Haar measure by the reciprocal gives limit one. The preimage of
the tube with center set \(\{1\}\) under the subgroup inclusion is
exactly this chart image.

The full adelic group satisfies the placewise condition with full local
groups. Consequently `topSliceEquiv` identifies each completion's group
of points with the corresponding one-place subgroup. Applying the chart
calculation there at both infinite and finite places and choosing the
resulting measures gives the desired family with `gaugeBall` as reference.

Use a rational basis to adjust the regular parameters at every place.
