# Aligning the stable covering tori

`GeometricCovers.align_stable` adjusts a comparison of the two cover diagrams
over the algebraic closure. It is the conjugacy step in constructing an
`Alignment` for an inner comparison.

Both stable covers are simply connected semisimple groups. Base change and
transport along the stable comparison preserve maximality of the two tori.
Conjugacy of maximal tori in the target stable cover therefore gives a point
of that cover and an isomorphism between the two tori.

Map the point both to the target stable subgroup and, by the given lift,
to the target ambient cover. The two resulting points have the same image
in the ambient group by the resolution square. Postcompose each comparison
with conjugation by its corresponding point. Naturality of conjugation
preserves each square, and now the stable covering torus inclusions also
commute with the comparisons. On ambient geometric points the change is
conjugation by the image of the chosen stable subgroup point.
