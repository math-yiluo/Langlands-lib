# Realization of an outside Hecke label

The unramified data in Arthur, *A stable trace formula I. General expansions*,
§3, are families of classes outside a finite set of places. This module
derives the product over those places from the spherical character on a
selected representation. The product is needed in `AdelicLevels.Realizes`
even when the evaluations at individual places are already known.

For a finite set \(V\) of finite places and an adele \(g\),
`Satake.nonLevelPlaces` consists of the places \(v\notin V\) where \(g_v\)
lies outside the specified level. Finiteness follows from the eventual
level condition on the adeles. Assume that the levels agree with the
subgroups of the Hecke spectrum. Given a nonzero fixed vector in the
spherical subspace and the one-place evaluations of its character,
`Satake.selected_finprod` computes the character on the away subgroup.

The proof inducts on a finite set containing all the off-level coordinates.
If it is empty, the single-coset operator fixes the vector, so its eigenvalue
is one. Otherwise remove one coordinate by multiplying by the inverse of
its one-place adele. The remainder has identity at that place.
`Satake.separated_place` and `Satake.Separated.eigenvalue` therefore
factor the eigenvalue into the one-place value and that of the remainder.
Normalization and bi-invariance give value one at every omitted coordinate,
which identifies the finite product with the `finprod`.

`Satake.realizes_of_single` obtains the fixed vector and spherical character
from `HasLabel` and applies this product identity. If \(V\) contains the bad
places and the Satake map is surjective in the sense of `SatakeSurjective`,
`Satake.existsUnique_realizes` obtains the one-place evaluations from
`exists_spherical` and proves uniqueness by separation at every good place.
Existence here is conditional on the stated surjectivity and selection
hypotheses.
