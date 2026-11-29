# Unit concordance outside a finite set of places

For a cyclic extension of number fields and a fixed positive matrix rank,
`CofiniteUnitConcordanceStatement` gives concordance of the two integral
subgroup indicators at all but finitely many finite places. The measures
are arbitrary Haar measures with mass one on the respective integral
subgroups. The upper group uses the completed tensor algebra, which can
be a product at these places.

The proof uses `eventually_ramificationIdx_eq_one` and specializes
`localUnramifiedUnitConcordance` with the proved field theorem
`unitFundamentalLemma`. It identifies the completed integer ring with the
canonical integers of the associated p-adic field. The lower spherical
unit is the resulting subgroup indicator, and Haar uniqueness with the
mass-one condition identifies the lower measure with `sphericalHaar`.
The equality of the two completion topologies gives the result at the
actual finite place.
