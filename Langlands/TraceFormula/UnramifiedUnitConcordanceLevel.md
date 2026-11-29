# A level with concordant unit tests

In a cyclic extension of number fields, any finite level can be enlarged so that the
integral indicators on the actual local matrix groups match at every omitted finite
place. Both ambient Haar measures give their respective integral subgroups mass one.
The proposition `UnramifiedUnitConcordanceLevelStatement` supplies
`UnitConcordanceOutsideLevel` for the enlarged level.

The local unit calculation uses the unramified fundamental lemma in the form
`localUnramifiedUnitConcordance`. At the lower place, `localIntegral_eq_sphericalSubgroup`
identifies the integral subgroup with the canonical spherical subgroup. Uniqueness of
Haar measure with mass one on this subgroup identifies the lower measure with
`sphericalHaar`. The zero diagonal index in the spherical Hecke algebra gives the integral
indicator. Equality of the coefficient topologies transports concordance to the actual
completion topology used in the adelic tests.

The enlargement in `unramifiedUnitConcordanceLevel` adjoins the base places with a
ramified place above them. The different ideal gives the finiteness needed for this
step through `eventually_ramificationIdx_eq_one`.
