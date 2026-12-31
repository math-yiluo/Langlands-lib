# Reduction of stable refinement to two inertia results

`specialOrbitReduction` proves the implication in
`SpecialOrbitReductionStatement`. The argument combines the component
calculation of `SpecialOrbitCodes`, the compactness bound of
`SpecialOrbitValuation` and the field comparison of
`SpecialOrbitEvaluation`.

Fix a special pair $A$ in the orbit with a stable model at its point. If
there is no such pair, every local witness is excluded by its own
specialness and stable model, and the empty set suffices. Otherwise a
geometric conjugator from the original point to the base pair allows
all transporters to be measured from the same base.

Apply `TwistedOrbitInertiaStatement` at this base point. Shrink its
neighborhood of the identity so that the point is fixed and the two
inner-form cochains and the base cochain are constant there. Local
constancy ensures this is still a neighborhood. For the finitely many
coordinates from geometric inertia, `coordinate_bound` produces one
compact set of adeles and finitely many additional geometric constants.

For every entry in the orbit, the identity fibre of its component
function is an open subgroup whose index is bounded by the size of the
component set. Given an arithmetic inertia test with the chosen bounds,
split the evaluated transporter and apply geometric inertia to the
resulting conjugator $g$. Its endpoint has integral coordinates, and
$g\tau(g)^{-1}$ fixes the base point. The stable membership supplied by
geometric inertia implies membership in the identity fibre by
`Entry.diff_mem`. All of these fibres therefore belong to the finite set
from `CompactInertiaFinitenessStatement`.

By `finite_functions` only finitely many component functions occur.
Choose a point from an entry realizing each such function. Equality of
functions implies stable conjugacy by `Entry.stable`, so these points
cover every permitted adelic witness in the geometric orbit.
