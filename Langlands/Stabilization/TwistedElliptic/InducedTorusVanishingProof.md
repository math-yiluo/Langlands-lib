# Primitives of continuous one-cocycles for induced tori

[`InducedTorusVanishingStatement`](InducedTorusVanishing.md) asks for
primitives with the convention $c(\sigma)=x(\sigma x)^{-1}$.
`inducedTorusVanishing` treats the two coefficient groups separately.

## Geometric points

The cocycle identity implies $c(1)=1$. Local constancy gives a finite
Galois extension on whose fixing subgroup the cocycle is identically one.
`GaloisCocycleFiniteRecovery` recovers its values over that extension.
Form the scheme cocycle `ofValues` and refine to the algebraic closure
cover. The values of this refinement are precisely $c$.
[`Cocycle.isTrivial_of_isInducedTorus`](../../GroupScheme/Rational/SimplyConnectedBorelTorusCocycles.md)
gives a primitive on the same cover. Evaluation at the identity and a
Galois automorphism gives the required equality by `value_coboundary`.

## Geometric adelic classes

By the [permutation basis result](../../Geometry/Building/Kottwitz/CentralTorusInertiaInjectivityProof.md)
the geometric cocharacter lattice has an integral basis permuted by the
absolute Galois group. Its coinvariants are therefore torsion free by
[`CoinvariantsNorm.eq_zero_of_smul_eq_zero_of_permuted`](../../Algebra/CoinvariantsNormTorsion.md).
The proof passes from an integral annihilator to its natural absolute value.
Thus the torsion subgroup has order one.

Local constancy gives a finite Galois level through which the argument of
$c$ factors. Its finite set of values can be represented at a common
larger level. At a sufficiently large level $L$ above both, the bound in
[`Adelic.ClassBounds.models`](AmbientClassFiniteProof.md) gives a finite
first cohomology group of order at most one for the class model $M$.
Lift the cocycle into this model using a section of restriction to
$\mathrm{Gal}(L/F)$ and the covering property of $M$. Equivariance and
injectivity of its evaluation map $\Phi$ imply the finite cocycle identity.

Its class equals the zero class. Applying `groupCohomology.H1π_eq_iff`
with zero first gives $\sigma v-v=-w(\sigma)$ for the lifted cocycle $w$.
Applying $\Phi$ and returning to multiplicative notation gives the desired
primitive $x=\Phi(v)$.
