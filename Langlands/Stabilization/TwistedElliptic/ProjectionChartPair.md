# Simultaneous product and quotient charts for two matrix maps

`ProjectionChartPair` records the output of adapting a pair of charts
with identical parameters to one projection. The first matrix map is used
on the source. The other is pulled back from a matrix map on the target.
The record contains both new charts on the source, a target chart, and
the lift of its parameters. It records the common differential of the
change of coordinates, the differential on kernel directions, the
vanishing kernel tangents of the pulled-back matrices and their agreement
with the target matrices on the transverse directions. `ChartDerivative`
is the continuous linear map type for a matrix differential.

`ProjectionChartPair.exists_pair` uses a nonzero Gram determinant and the
matrix multiplication laws for the first chart. Given `KernelParameters`,
continuity of the kernel family at zero and an injective strict matrix
differential, `Chart.exists_adaptation` supplies a single change of
parameters. `Adaptation.exists_chart` applies it to both charts.
`Chart.exists_quotient` projects the second one and computes the
transverse tangents. On the first chart, restriction to vectors \((w,0)\)
recovers the prescribed kernel family because the lift starts at the
identity. The chain rule and uniqueness identify its strict differential
on every kernel vector.

For charts realized on the same regular parameters, the final three
lemmas translate the kernel differential and transverse tangents into
representation differentials on the Lie algebra. `RegularParameters.pair_frame`
uses `RegularParameters.inFrame` twice with the same linear change of
parameters and therefore the same basis after scalar extension. These
are the inputs for `kernelBlock_of_frames` and `CentralSequence.quotient_gram`.
