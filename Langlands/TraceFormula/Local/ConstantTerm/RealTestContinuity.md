# Continuity from evaluations on fixed supports

`continuous_test_of_chart_eval` gives a criterion for continuity of a complex
linear map between spaces of compact smooth manifold tests in `testTopology`.
Suppose that the image of every family with a common compact support bound has
a common compact support bound. It suffices to check each output evaluation on
inputs extended from one chart and supported on a fixed compact subset of its
target. The output manifold is Hausdorff, locally compact and second countable,
with finite-dimensional real model space.

## Proof

For a fixed compact subset of a model space, the tests supported there form a complete space by
`completeSpace_compactSmoothTests`. The embedding by the derivative structure
maps gives first countability. For a linear map between two such spaces,
its graph is the intersection over points $x$ of the sets of pairs $(f,g)$ satisfying
$g(x)=(Tf)(x)$. These sets are closed by the evaluation hypothesis. In
`continuous_fixed_test_of_eval` the coordinate criterion
`FrechetStages.continuous_of_coordinates` applies with the output space as each
stage and identity maps. Evaluations separate functions by extensionality.

For output supported on the inverse chart image of a fixed compact,
`continuous_test_of_chart_support` restricts to the chart and extends by zero
in the model space. At any point, evaluation of this transform is either zero
or an evaluation on the manifold. The fixed support argument gives continuity
of the transform. Extension to the manifold through the open chart test space
is continuous by the definition of the topology and recovers the original map.

For a general compact output bound, choose finitely many chart sources covering
it and a smooth partition of unity on the compact subordinate to this cover.
Multiplying by a partition function gives a linear map with continuous
evaluations. Its support lies in the intersection of the compact with the
closed support of that function. The chart image of this intersection is
compact and lies in the chart target. Thus every summand is continuous. The
finite sum agrees with the original map on the compact by the partition
identity, and all terms vanish outside it.

Finally the definition of `testTopology` and the universal property of
`TestFunction` reduce continuity on the input side to extension from compact
subsets of open chart targets. The image of each such compact
under the inverse chart supplies the input support bound.

`continuous_chart_eval` also gives joint continuity in the input chart test
and the evaluation point. On the chart source use continuous evaluation in the
model space. Off the source there is a neighborhood disjoint from the common
compact support, on which every evaluation is zero.
