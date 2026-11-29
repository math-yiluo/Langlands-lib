# Rational points in a compact set modulo scalars

Conjugating the units of a rational basis of a division algebra gives a continuous
finite tuple of adelic group points. Scalar multiplication leaves this tuple
unchanged. A rational point yields a tuple in the finite product of the
closed discrete principal subgroups. Only finitely many such tuples occur in
the image of a prescribed compact set, even after that set is multiplied by
all scalar ideles.

Localization at a finite place is injective on rational points because it
extends each regular coordinate along the field embedding into the completion.
Delete the finitely many localized conjugation tuples that differ from the
identity tuple. Their complement pulls back to a scalar-saturated open
neighbourhood of the identity in the local unit group.
`exists_divisionScalarPeriodizationCutoff` shows that a rational point in
the compact set times the scalar ideles and in this local neighbourhood
commutes with every rational basis element. It therefore lies in the centre
of the algebra and is a rational scalar unit.

The same tuples separate the left cosets of the rational scalar subgroup.
If two representatives have the same tuple, the inverse of one times the
other commutes with all the basis units. `finite_rationalScalarCosets_of_compact_mul`
uses this injection to prove that a compact adelic set times all scalar
ideles meets only finitely many rational scalar classes.

These finiteness and separation lemmas isolate the identity term in
`divisionScalarPeriodization` for prescribed local factors of division units.
