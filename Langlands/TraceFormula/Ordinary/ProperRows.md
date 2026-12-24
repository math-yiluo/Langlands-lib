# Local finiteness on the proper inducing spaces

For each pair of a proper Levi and a regular Weyl class in the discrete
sum, `DiscreteComponent.FiniteInducingRows` requires finite dimension
of `boundedRows` at every compact open finite level and every bound
$L\ge 1$. The representation is the realized right action on the source
inducing space at zero. The frame is projected to the norm-one tangent
space as in `mainTerm.FiniteResidualRows`. The condition is vacuous if
there are no regular pairs.

`proper_finiteProfiles_of_rows` applies the separation theorem from
`ProfileWindow`. By `AtZero.action` the action in the trace term is the
restriction of this right action. The positive split centre acts trivially,
so inflating along the norm-one projection recovers the action by
`normOneInduced_projection`. This identifies the representation entering
the eigenblocks, without any estimate on the standard intertwining operator.

With an adapted frame and its radius Casimir identity, `finiteProfiles_of_rows`
combines this argument with `mainTerm.finiteProfiles_of_residual` for the
regular action. `estimated_of_rows` then uses `estimated_of_finiteProfiles`
to obtain the translate estimates at every radius and every norm-one test.
Both local finiteness conditions are hypotheses of this deduction.
