# Restriction of relative Weil direct sums to local exact classes

`ofRepresentation_eq_sum_of_equiv_directSum` identifies the continuous exact
class of a representation equivalent to a finite direct sum with the sum of
the classes of its factors. It uses `DirectSum.linearEquivFunOnFintype` to
identify the action with the componentwise product action and applies
`ofRepresentation_eq_sum_of_equiv_pi`.

In `continuousRestrict_ofRepresentation_eq_sum_of_conj`, the action of the
conjugating group element gives an invertible linear intertwiner between the
two restrictions of the lower representation. Restricting the supplied
direct-sum equivalence gives the second intertwiner. Their composite permits
applying the direct-sum class identity to the continuous local factors.

`continuousRestrict_localExactClass_eq_sum` applies this argument to
`localExactClass` and the intermediate-field inclusion of relative Weil
groups. It uses the underlying monoid homomorphism of the inclusion and
uses the given continuous maps from the local Weil groups to form the
continuous local classes. The conjugation hypothesis is the form of the
local comparison in a tower of relative Weil groups. The direct-sum
identity is derived from additivity of exact classes and counts each
index of the upper family once, including repeated representations.
[Relative Weil tower comparison](../../ClassFieldTheory/Global/RelativeWeilLocalTower.md)
