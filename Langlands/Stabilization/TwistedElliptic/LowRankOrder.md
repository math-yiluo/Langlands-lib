# Orthogonal localization in absolute rank at most one

Let $G$ be a connected reductive group over a number field $F$ and suppose
that $G$ is $F$-isomorphic to the determinant-one isometry group of a
nondegenerate scalar quadratic form in dimension $1$, $2$ or $3$.
`shaOrder_of_smallSpecialOrthogonal` proves `HasShaOrder` for $G$, the
equality of `Nat.card` for `ShaOne G` and `Singular.DualCentreSha hG`.
This is a consequence of the cyclic splitting criterion in `ClassicalHasse`.

## A criterion on the geometric torus

`lineOfInjection` gives a linear equivalence with $\mathbb Z$ for a nonzero
$\mathbb Z$-module embedding in $\mathbb Z$. The embedding proves cyclicity,
and the integer multiples of any nonzero element certify infinitude.
`cyclic_of_injection` uses `cyclic_of_line` on this module and treats
the zero module separately. Thus any group acting linearly on such a
module has cyclic quotient by the kernel of its action.

In `cyclic_of_smallTorus` the chosen maximal torus over the algebraic
closure embeds as a closed subgroup of a split torus indexed by a finite
subsingleton. The induced map of cocharacter lattices is injective. In
split coordinates, summing the coordinates is injective even when the
index set is empty. Hence the preceding argument applies. The projection
to the algebraic fundamental group is surjective and equivariant, so the
Galois action on this quotient still has cyclic image. The embedding itself
requires no Galois equivariance.

## Application to quadratic forms

For dimensions one and three, `oddOrthogonalIso` and conjugacy of maximal
split tori identify the geometric torus with the diagonal model of rank
zero or one. For binary forms, `cyclic_of_binary` embeds the geometric
torus into the full split orthogonal group and factors the embedding through
its identity component. The diagonal torus maps isomorphically onto that
component. In each case `shaOrder_of_specialOrthogonal_of_cyclic` now
applies, using the Hasse principle for the given rational isometry group.
