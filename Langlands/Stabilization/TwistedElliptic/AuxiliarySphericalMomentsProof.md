# Laurent moments at infinitely many finite places

`auxiliarySphericalMoments` proves
[`AuxiliarySphericalMomentsStatement`](TamagawaSphericalComparison.md)
for a simply connected non-quasi-split group over a number field.

The [arithmetic reduction](TamagawaMomentReduction.md) takes two local
theorems in the same universe as the number field.
[`Hecke.reductiveCornerFiniteType`](../../Representation/Hecke/ReductiveCornerFiniteTypeProof.md)
gives finite generation of the Hecke corner, and
[`Hecke.splitSphericalCharacterUnbounded`](../../Representation/Hecke/SphericalCharacterBoundProof.md)
rules out spherical characters bounded in the \(L^2\) norm at the split places
used in the proof.

The reduction finds a good split place outside any prescribed finite set.
There it normalizes Haar measure to give the hyperspecial subgroup mass one.
The [local criterion](TamagawaCornerMoments.md) uses finite generation and
character unboundedness to obtain a bi-invariant element \(b\) of \(L^1\)
norm at most one. The real identity values of \((b^* b)^k\) are moments
of a diffuse law on the unit interval. The [circle lift](TamagawaDiffuseMoments.md)
realizes the Laurent multiplier \((1+\operatorname{Re} z)/2\) with a
probability measure equal to the product of the point mass on `Unit` and
the lifted circle law. This gives absolute continuity with respect to that
product. At \(k=0\) the normalized corner unit has value one at the identity,
matching the total mass of the law.
