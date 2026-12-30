# One comparison for several matrix pairs

`HasCommonCharts f g Q M N` requires unital multiplicative matrix maps
and a pair of charts with nonzero Gram determinants. Their parameters
must be `f` and `g`, and the tangent families must be related by `Q`
up to conjugation over the indicated coefficient algebra. The sizes of
the matrix maps may vary while the parameters and `Q` stay fixed.

Each such pair gives an instance of `LocalRatio` by taking the two
singleton tubes. For a `ChartField` and a nontrivial coefficient algebra,
`HasCommonCharts.measures` starts from one such pair on locally compact
second countable subgroups with Borel measurable structures. It calibrates
the source Haar measure against the target Haar measure using that pair.
`Calibrated.of_params` transports calibration to any pair admitting the
same data. For each such pair, `Calibrated.change` extends the equality
to the arbitrary nondegenerate charts allowed by `LocalRatio`.
Pulling the tubes back to the subgroups then gives the claimed limit.
The result concerns the simultaneous choice of measures given the
geometric data and does not assert that the data always exist.
