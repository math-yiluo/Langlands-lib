# From one gauge chart to the intrinsic trace product

`intrinsicTraceProductReduction` proves `IntrinsicTraceProductReductionStatement`.
The connected covolume calculation is assumed through
`RationalGaugeProductStatement`.

Fix a representation and the rational matrices \(X_i\) of the gauge
product. Let \(q=\det(\operatorname{tr}(X_i X_j))\), which is nonzero by
hypothesis. At a place \(p\) let \(a\) be the chart supplied by
`LocalGaugeMeasure`. By `map_gramOf` and compatibility of determinant with
scalar extension, the Gram determinant of \(a\) is the image of \(q\).
Its trace density is therefore \(w_p=\sqrt{|q|_p}>0\).

For any chart \(c\) in the same representation with nonsingular Gram
matrix, `Chart.exists_transition_same` gives a continuous linear
equivalence \(L\) from the parameters of \(c\) to those of \(a\). In
particular their dimensions coincide. Take an auxiliary additive Haar
measure \(\nu\) on the common parameter space. By the small-ball estimates
in `Chart.exists_volumeLimit_of_control`, the ratios
\(m_p(c(B_r))/\nu(B_r)\) and \(m_p(a(B_r))/\nu(B_r)\) have positive
limits \(x\) and \(y\). For local multiplicity \(k\),
`Chart.HasVolumeLimit.change` gives \(x=y\|\det L\|^k\).

The differential of \(c\) is the differential of \(a\) composed with
\(L\). Thus `Chart.gramOf_det_linear` multiplies the Gram determinant
by \((\det L)^2\), giving the same factor \(\|\det L\|^k\) for the trace
density. Consequently
\[
  w_p\,\frac{x}{y} = \operatorname{density}(c).
\]
Multiply the quotient of the two ratios by \(w_p\) and by the mass of
\(a(B_r)\) divided by the prescribed parameter volume. This last quotient
tends to one by the gauge hypothesis. Positivity of \(y\) makes both
\(\nu(B_r)\) and \(m_p(a(B_r))\) nonzero and finite for all sufficiently
small positive radii. Cancelling them gives `LocalGaugeMeasure.toTrace`
for the rescaled measure \(w_p m_p\). `GaugeMeasureAt.toTrace` applies
this at each type of completion with its specified multiplicity.

Finally `hasProd_gramFactor` gives \(\prod_p w_p=1\).
`BoxMeasures.rescale` absorbs the finite products into the outside measures,
and `BoxMeasures.UnitLimit.rescale` preserves their limiting normalization.
The global measure is unchanged, so it still has the required strip
covolume. The parameter volume functions are unchanged as well, hence they
retain the required uniformity over groups with isomorphic geometric
character modules.
