# Local chart data for the special adelic space

`Enlargement.Inner.LocalChartsAt` specifies a common choice of parameters
for the two subgroups supported at a single place. The subgroups are
those of the geometric stabilizer and the image of the connected stable
model. The condition asks for a common comparison of tangent bases over
some nontrivial commutative algebra over the completion. For each matched
pair of representations these parameters and this comparison must realize
`HasCommonCharts`. The charts have nonsingular trace Gram matrices.
The exponent in `chartPower` is the place multiplicity at infinity
and one at finite places. By cases on the place, `ratioAt_iff` identifies
the local test with `LocalRatio` for these choices.

`LocalChartsAt.ratios` obtains at least one test at each place for
any matched pair from this hypothesis. `LocalChartsAt.measures` first
uses closedness of the two subgroups to obtain local compactness and
second countability. Starting with the pair from `innerMatched`, it
applies `HasCommonCharts.measures` to obtain two Haar measures that
work for all the local tests. `LocalChartsAt.normalization` chooses these
measures place by place. The preservation argument of
`LocalNormalization.ofCompare` makes them compatible with every
outside comparison.

The conditional theorem `specialTransport_of_localCharts` combines this
with the inner form and closedness results. It assumes the connected
Tamagawa statement and, for each admissible representative, both the
local chart hypothesis at every place and a homeomorphism satisfying
`OutsideMap` away from a finite set. This single adelic comparison,
together with local ratio tests for one matched pair of representations, gives a transport test. The local normalization gives the common
scalar for the box limits. `innerTransportReduction` then supplies
existence, right invariance and uniqueness of the transported measure.
This argument leaves the two geometric hypotheses and the connected
Tamagawa statement as inputs.
