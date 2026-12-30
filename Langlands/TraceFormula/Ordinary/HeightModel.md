# Identifying induced spaces by the relative height

Fix a Levi inclusion \(M\le N\) and an unrestricted inducing label at radius
\(t\). For the family of twists by relative unitary characters,
`HeightModel` assumes a common finite measure concentrated on the chosen
compact points and the `SectionNorm` law at each twist. It also assumes a
continuous relative height \(H\), equal to the identity on those points.
For each character \(\eta\) the functions
\[
  g\longmapsto \eta(H(g))\,s(g)
\]
as \(s\) runs through the untwisted sections must give exactly the image
of evaluation on the twisted sections. This equality concerns functions on
the whole norm-one group.

The character values are nonzero, so the displayed map `twistEval` is
injective. Identifying both spaces of sections with their common image
gives `twist`. The sections correspond pointwise on the compact points,
hence have equal norms by `SectionNorm.norm_eq`. Density on both sides
extends `twist` to a unitary equivalence. Its inverse gives `picture`,
a `CommonPicture` based at the trivial character. `SectionNorm` also yields
separability at the base and determination of each section by its compact
values.

This is a sufficient criterion for the common compact realization used
to study induced test actions in the weighted traces of J. Arthur,
*A stable trace formula I. General expansions*, §3, pp. 47–49,
(3.14)–(3.15). The criterion and the Hilbert space construction are
internal to the treatment of the split terms. The height and the
description of the section images remain hypotheses.
