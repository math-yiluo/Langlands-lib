# Positivity of the exterior factor of a restricted adelic tensor

`FinitePlaceExteriorPositivityStatement` uses the exterior factor
`finitePlaceExteriorFactor` of a restricted adelic tensor. For all places
in the chosen set except the distinguished finite place, the local test
is real and nonnegative. The exterior factor is then real and
nonnegative at every adelic point. It is strictly positive at a point
whose coordinates outside the chosen set belong to their level
subgroups and whose retained local tests are strictly positive there.
No condition on the omitted local test is needed.

The proof identifies the exterior with the real-valued product of the
retained real parts, restricted by the indicator of the outside level
condition and then included in the complex numbers. The product is
nonnegative by the individual signs, and outside the indicator set the
exterior is zero. Inside the set the positivity implication is
`Finset.prod_pos`. An empty product has value one.

For a calibration with a nonzero orbital integral of the omitted
factor, this supplies the exterior sign condition. If the required
positivity holds at the selected rational norm-one point itself, the
positive-torus shift can be the identity.
