# Chart independence of adelic tube volumes

`adelicTubeRatio` proves `AdelicTubeRatioStatement` from
[AdelicTransportSteps](AdelicTransportSteps.md). It compares any two
charts with nonsingular trace Gram matrices for the same one-place
subgroup, representation and Haar measure. Only multiplicativity and
preservation of the identity are needed from the matrix representation.
The proof uses the given charts and does not require a separate
existence theorem for charts.

## Local change of variables

`TraceDensity.Chart.tendsto_volume_ratio` treats a subgroup with a
second countable topology and an s-finite Borel Haar measure \(m\).
Let \(c,a\) be charts with matrix map \(M\). Write \(k\) for the
exponent in `ChartField`, and \(B_r\) for the parameter ball of radius
\(r\) about zero. In formulas, a chart letter denotes its parametrization.

By `Chart.exists_transition_same` in
[TraceDensityTransition](TraceDensityTransition.md), nonsingularity of
the Gram matrices gives local transitions in both directions with inverse
linear differentials. The differential \(L\) from \(c\) to \(a\) is a
continuous linear equivalence, so `Chart.dimension_eq` identifies the
two dimensions. Choose one additive Haar measure \(\nu\) on the common
parameter space.

For each chart, `Chart.hasStrictProduct` gives strict differentiability
of the coordinate product at the origin with derivative addition. By
`ChartField.control` and `Chart.exists_volumeLimit_of_control`, there
are positive real coefficients \(x,y\) with
\[
  \frac{m(c(B_r))}{\nu(B_r)}\longrightarrow x,\qquad
  \frac{m(a(B_r))}{\nu(B_r)}\longrightarrow y
  \quad (r\downarrow 0).
\]
The two-sided comparison in `Chart.HasVolumeLimit.change` gives
\(x=y\,\|\det L\|^k\). It uses the change of additive volume by a
linear map and the small-ball bound for the transition after removing
its linear part. These inputs are part of `ChartField` or follow from
`ChartField.expansion`.

The tangent matrices of \(c\) are the linear combinations of those of
\(a\) given by the columns of \(L\). The trace Gram determinant thus
acquires the factor \((\det L)^2\). Applying `Chart.Transition.density`
gives
\[
  \mathrm{density}(c,k)=\|\det L\|^k\,\mathrm{density}(a,k).
\]
Cancel \(y\) and the positive density of \(a\) in the two equalities.
`Chart.calibrated_iff` in [TraceDensityCalibration](TraceDensityCalibration.md)
then gives the desired ratio limit, using the common finite positive
measure of the parameter ball for \(r>0\).

## Extension to a tube

Let \(S\) be a closed adelic subgroup with membership tested place by
place. `IsPlacewise.calibratedAt` chooses Haar measures \(m_q\) on the
one-place subgroups and applies `IsPlacewise.boxMeasures` to the given
Haar measure \(m\) of \(S\). The subgroup supported at \(p\) is closed,
locally compact and second countable. Its Haar measure is therefore
s-finite, as required for the local comparison.

By `outside_singleton` and `BoxMeasures.tube` in
[AdelicStabilizerSlice](AdelicStabilizerSlice.md), the pushforward of
\(m\) to the ambient group assigns a tube \(c(B_r)C\) real mass
\(\nu_{\{p\}}(C)\,m_p(c(B_r))\). The outside mass is positive and
finite because \(C\) is a compact identity neighborhood.
`BoxMeasures.calibrated` cancels this factor for the two charts and
applies the local limit with the second chart in the numerator. For a
representation evaluated at \(p\), `ChartField.infinitePlace` supplies
exponent one at real places and two at complex places, and
`ChartField.finitePlace` supplies exponent one at finite places.

Finally `AdelicPair.isClosed_stab` and `AdelicPair.stab_isPlacewise`
provide the two subgroup hypotheses for \(S=\mathrm{stab}(x)\).
Affineness and local finite type of the enlarged group follow from
connected reductivity. This specializes the comparison to the stated
transport test.
