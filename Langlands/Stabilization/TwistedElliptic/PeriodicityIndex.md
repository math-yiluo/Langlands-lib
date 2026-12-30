# Open subgroups of adelic tori and classes

The lemmas here reduce the index required in `SpecialPeriodicity` to an
openness condition and the index of the class edge.

## A torus over the adeles

Let \(U\) be an open subgroup of \(T(\mathbb A_F)\) containing \(T(F)\).
By `exists_largestSplitSubtorus` and `SplitPartCharacters`, restriction to
the largest split subtorus is injective on rational characters. Its range
has finite index by `CharacterRestrictionFiniteIndex`, since the torus is
commutative. This gives the continuous logarithm section `logSection`.
Its image is connected, contains the identity and hence lies in the clopen
subgroup \(U\).

Use `normOneFactor` to remove this image from an arbitrary point. By
`hasCompactNormOneRationalCover_of_isTorus` a principal multiple of the
result lies in a fixed compact set of norm-one points. Both adjustments
preserve the coset modulo \(U\). The compact set thus maps onto the discrete
quotient, proving its finiteness.

## Passing to classes

For a three-term complex the class edge kills principal points. Indeed
`extend_adelicPoint` makes their extensions diagonal, so reducing the last
component of the edge triple modulo geometric points gives the unit triple.
If a subgroup of degree-zero classes contains the edge of a neighbourhood of
one, its inverse image is therefore open and contains the principal points.
The preceding result gives this inverse image finite index. If the edge
range has finite index as well, `Subgroup.index_map` gives finite index for
the image of the inverse image and hence for the original subgroup.
