# Fixed vectors for the outside compact subgroup

In Arthur, *A stable trace formula I. General expansions and asymptotic
formulae*, §3, pp. 39–42 and 48–49, extension by the outside unit
restricts the spectral indices to representations unramified away from
$V$. This module gives the argument on the norm-one group for the
ordinary characters occurring in (3.5)–(3.6) and for weighted traces on
the same unitary models.

Let the test be in `CentralDatum.Level.space`. The level provides a
compact subgroup $K$ of the complement of the places in $V$. Its image
in the adelic group lies in the norm-one subgroup by compactness.
`Unramified` means that the irreducible unitary class on the norm-one
group has a nonzero vector fixed by that image. This criterion uses the
specified compact subgroup, with no assertion of hyperspeciality.

`LeftInvariantProjection` requires only that the central projection of a
compactly supported continuous function be left invariant under $K$.
`leftInvariantProjection_of_project_eq` verifies this condition for every
lift of the prescribed adelic extension. At $V$ the
translating element is trivial and away from $V$ the unit is bi-invariant.
`UnitaryClass.fixed_of_project_left` handles this weaker invariance for
any group with a central subgroup and compatible quotient measures.
Translating the lift on the left preserves its central projection and
therefore its integrated operator on a class with the matching central
character. Applying the action isometry to the integral of the translated
lift and changing variables by left invariance recovers the original
integral.

Consequently every value of the integrated operator is fixed by $K$.
Without a nonzero fixed vector the operator is zero, so its trace
after composition with any bounded weight is zero as well.
`hasSum_operators_unramified` restricts a convergent series obtained by
applying a zero-preserving function to each integrated operator. Indeed,
the support is contained in the unramified indices. Taking scalar
multiples of the trace gives `hasSum_unramified_of_leftInvariantProjection`
for arbitrary such functions on the group and `hasSum_unramified`
for the level's chosen lift. No spherical labels enter this argument.
For proper induction one still needs a relation between fixed vectors in
the induced space and in the inducing representation.
