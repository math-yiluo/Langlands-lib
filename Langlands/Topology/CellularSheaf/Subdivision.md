# Subdivision on locally finite cell decompositions

Import `Langlands.Topology.CellularSheaf.Subdivision`. Names are relative
to `Langlands.Topology.CellularSheaf`. The source is J. M. Curry,
*Sheaves, Cosheaves and Applications*, arXiv:1303.3255,
`curry-1303-3255-sheaves`, SHA-256
`82e95395b95777063dad315bcaa8501beb2b07afde8591fd736e6642927cc912`.

## Geometric hypotheses

`Cells X P` isolates the part of Definition 4.1.1 (p. 67) used here.
The open cells `region p` are nonempty connected pairwise disjoint
subsets, locally finite in `X`. Each closure is compact and covered by
the partition. A point of `region p` lies in the closure of `region q`
exactly when `p ≤ q`. The space `X` may be the underlying space itself,
or the cells may cover a closed subset of a larger space. Openness of a
cell in the ambient space is unnecessary. The hypotheses allow more than
regular cells since there is no ball condition or uniform dimension bound.

`Cells.Refines L K` asks that the finer cells cover the coarser cells and
that each finer cell lie in a coarser cell, as in Definitions 5.1.5–7
and Claim 5.1.6 (p. 83). `Refines.carrier` takes this containing cell,
which is unique by disjointness. Monotonicity follows by taking closures
and testing at a point of a fine face. `fibre_cover` gives the union
formula for each old open face. `carrier_trans` uses uniqueness for two
successive subdivisions.

## From geometry to descent

`Cells.Refines.isCarrier` proves all hypotheses of the linear comparisons
of `Langlands.Topology.CellularSheaf.Sections`. Nonemptiness and coverage
give surjectivity. Local finiteness makes the set of cells meeting a given
compact closed cell finite, proving `fibre_finite`. Given a fine face `x`
whose carrier is below `p`, a point of `x` lies in the closure of the
old region at `p`. This closure is a finite union of the closures of the
fine cells with carrier `p`. The frontier condition at the point gives
the required coface of `x` (`lift`).

For `constant`, colour the cells over `p` by a predicate invariant along
comparisons in that fibre. For each colour form the finite union of the
closures of the cells of that colour. These closed sets cover the old
open face. If both colours occur, connectedness gives a point of the old
open face in both closed sets. The fine cell containing the point still
has carrier `p` and is a face of cells of both colours, a contradiction.
This supplies the connectivity needed in degree zero in the setting of
§7.3.2, Definition 7.3.8 and Theorem 7.3.9 (pp. 127–128).

Thus for `h : L.Refines K`, use `h.isCarrier.sectionsEquiv F`,
`h.compactEquiv F` (defined by `h.isCarrier.compactEquiv F`) and
`h.isCarrier.homEquiv F G`. Their evaluation and naturality formulas apply
without further hypotheses. Composition uses `carrier_trans`, the three
`IsCarrier` lemmas ending in `_comp` and the corresponding `_congr`
lemmas for transport along equality of carriers.

## Compact support and isomorphisms

`Cells.support` is the union of the open cells at which the section is
nonzero. It is also the union of their closures (`support_eq`) because a
zero value propagates to every coface. This union is closed by local
finiteness (`isClosed_support`). `compact_iff` identifies membership in
`compact F` with compactness of this geometric support. One direction uses
a finite union of compact closures, the other uses local finiteness on a
compact set. This justifies the finite-support extension of the finite
compact-cell case of Definition 5.1.15 (p. 88) explained in `Sections`.
`Refines.support_pull` proves equality of the geometric supports on the
two sides by evaluation and coverage.

`Cells.Iso` is a homeomorphism with a bijection of open cells respecting
their images. `Iso.orderIso` recovers both directions of the order from
preservation of closure. `Iso.square` proves commutation of the fine and
coarse reindexing maps with carriers when both isomorphisms have the
same underlying homeomorphism. For `sections_square`, `compact_square`
and `hom_square`, this equality identifies the two composite pullbacks
by the induced identity morphism of sheaves. The comparisons commute
under this identification. In particular, the argument needs no choice
of affine coordinates.
