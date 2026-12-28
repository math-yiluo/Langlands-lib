# Topology of the absolute Weil group and the field subgroup

Let $S$ be a system of Weil maps over a number field $F$ in an ambient
field $\Omega$. `WeilTower.absolute_polish` and `absolute_baire` give
the Polish and Baire properties of its absolute Weil group $W$ with the
induced product topology of `AbsoluteWeilGroup`.

## The topology of the limit

The principal idèles are closed. Their image under the units projection
is a subset of the closed discrete principal adèles. Pulling back this
closed image gives precisely the original subgroup by injectivity. The
closed embedding of units into the product of adèles and their opposite
gives local compactness and second countability of the idèles. The
idèle-class quotient is therefore locally compact, second countable
and Hausdorff. Apply `locallyCompactGroup_polishSpace`.

Each relative extension is homeomorphic to the product of the idèle
class group with the finite discrete Galois group, so it too is Polish.
The family of levels is countable by `countable_levels` in `AbsoluteLevel`.
Compatibility of a family in the product is an intersection of closed
equalizers of continuous maps. Hence $W$ is a closed subspace of a
countable product of Polish spaces.

## The map to idèle classes

Assume $\Omega/F$ is Galois. For a finite Galois layer $K$, write $U_K$
for the subgroup of $W$ fixing $K$. The projection of an element of
$U_K$ into the relative extension has trivial Galois coordinate.
Its first coordinate defines `fieldClass`, a continuous homomorphism
$U_K\to C_K$. Multiplicativity uses normalization of the factor set.
`inclusion_fieldClass` identifies its composite with the idèle-class
inclusion as the restriction of the level projection.

Surjectivity follows by lifting the image of an idèle class along the
level projection. The theorem `Ordinary.Local.weilLevelAbelianization`
applies by [`WeilAbelianization.level_surjective`](../Local/WeilAbelianizationProof.md).
It identifies the kernel of the level
projection in $W$ with the closure of $[U_K,U_K]$ and proves openness
of the projection. For an open subset of $U_K$, use openness of $U_K$
in $W$ and pull the projected open set back along the continuous
idèle-class inclusion. Its preimage is the image by `fieldClass`, proving
`fieldClass_open`.
