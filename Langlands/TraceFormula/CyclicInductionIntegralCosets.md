# Integral orbital factors at almost all places

The integral coset condition says that a conjugator carrying the given
element into the integral subgroup is a centralizer element times an
integral element. At a good basis place,
`induction_integralCosetCondition` pulls this condition back from the target
to the source. It lifts the target centralizer factor by the local
centralizer isomorphism and uses the integral-subgroup criterion for the
remaining factor.

`induction_exists_goodPlaces` constructs a finite enlargement of the set
of explicit local factors. It includes the exceptional places for the
basis, integrality and the target coset condition, as well as a given
second finite set and the support of the transfer-factor deviations from
one. The upper and lower coset conditions then hold outside the enlarged
set and the transfer factors on the enlarged set have product one by the
assumed global product formula.

This is the integral coset reduction for the unit factors used in the
orbital product in Henniart–Herb, §7.7.
