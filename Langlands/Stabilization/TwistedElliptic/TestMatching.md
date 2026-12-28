# Matching points over the geometric adeles

`TestIso` describes a family of multiplicative equivalences on points,
natural in schemes over the geometric adelic test scheme. `Identifies`
says that the equivalences carry the source subgroup onto the target
subgroup on each such scheme.

This gives a version of `AdelicPair.Aligned` for the change of group in
Labesse, *Stable twisted trace formula, elliptic terms*, IV.2.1, p. 513.
The two central enlargements need not have the same auxiliary torus.
`TestIso.Matches` requires that on every further test, whenever the
source point differs from the image of $g$ by a point of its auxiliary
torus, the target point differs from the image of the transform of $g$
by a point of its own auxiliary torus.

To check this relation it suffices to have one such pair of parts
(`Matches.of_part`), assuming `Identifies`. Indeed, by `HasPart.iff_of_part`
the ambiguity is in the intersection of the center and the original
subgroup. Naturality and surjectivity on points carry the center into
the center, and `Identifies` handles the subgroup. The relation descends
along fppf covers by pulling a cover back to the further test and using
`HasPart.descend`. Local decompositions then give closure under products.
The inverse property follows directly by inverting parts.

For a fixed geometric adelic source point, `matchingCoset` is the coset
of matches under the auxiliary target torus. It has local sections by
local decomposition, and two matches differ by a point of this torus by
applying the product and inverse laws. Conversely, such a change preserves
all the part tests. `exists_match` applies `GeomAdelicCoset.nonempty_of_isTorus`
to obtain a global match. Only the torus case of this existence result is used.
