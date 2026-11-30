# Adelic splitting with twists and integral conditions

`finiteSetDecompositionFin` reindexes `finiteSetDecomposition` by `Fin m`
for use with finite product integration. If a continuous adelic twist acts
coordinatewise, `awayKernelTwist` is its restriction to the complementary
factor, and `twist_finiteSetDecompositionFin` gives its formula on the
product. `awayUnitSubgroup` imposes the local integral conditions on
the complement. Uniform integrality lets one insert the product of the
compact local unit subgroups into the adelic group continuously, so its
image `awayUnitSubgroup` is compact.

`isTwistedCosetCondition_awayUnit` derives the coset condition on the
complement from the local conditions. For an adelic conjugator taking
the twisted point into the units, choose a unit factor at each place
outside the finite set. Uniform integrality lifts this family to an
adelic unit `k`. The quotient `x k⁻¹` is then in the adelic twisted
centralizer by the local equations. This supplies the unit-indicator
factor in the restricted product orbital integral.
[Finite-set decomposition](../Global/AdelicFiniteSetSplit.md)
[Coset condition](UnitTwistedOrbitalCoset.md)
