# Unitary Frobenius classes from the spherical involution

This is an internal step relating the representation at the start of the
proof of Lemma 3.2 in Arthur, *A stable trace formula I. General
expansions*, p. 43, to the unitarity condition used for the opposite
outside factors in `OutsideInverse`.

`HermitianTransform` is a compatibility hypothesis on the local Satake
parametrizations at all good places. For each class $c$ there must be a
representative $x$ for which $y=(x^*)^{-1}$ is also a Frobenius lift. For
each $g$ the hypothesis requires the identity
\[
 d(g^{-1})\,\mathrm{eval}([y],g)
   =d(g)\,\overline{\mathrm{eval}(c,g^{-1})}
\]
for some transversals of the two double cosets with the indicated sizes.
The division by degrees implicit in this formula matches the mass-one
convention for the level.

For a `Spherical` family the same identity holds with $c$ in place of
$[y]$ on the left. `Spherical.unitary` cancels the positive inverse degree
and uses separation by all double cosets. Equality of classes is precisely
conjugacy by the dual group, which gives `Satake.Unitary`.

`spherical_of_realizes` takes a `UnitaryClass.HasLabel` witness on the
norm-one group and an `AdelicLevels.Realizes` witness for its outside
character. It uses a nonzero fixed vector for the inflated representation,
identifies the levels and applies `spherical_of_selected`. Under the
transform hypothesis `unitary_of_realizes` gives unitary classes.
`exists_unitary_of_hasLabel` instead assumes local Satake surjectivity,
matching levels and exclusion of the bad places. It produces a family with
the required one-place values. This last conclusion does not include the
factorization on arbitrary outside double cosets in `AdelicLevels.Realizes`.
