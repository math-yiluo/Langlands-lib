# Cellular sheaves and linear descent on face posets

Import `Langlands.Topology.CellularSheaf.Sections`. All names below are in
`Langlands.Topology.CellularSheaf`.

## Conventions

The source is J. M. Curry, *Sheaves, Cosheaves and Applications*,
arXiv:1303.3255, `curry-1303-3255-sheaves`, SHA-256
`82e95395b95777063dad315bcaa8501beb2b07afde8591fd736e6642927cc912`.

* In Definitions 4.1.5–6 (pp. 68–69), a face has an arrow to each coface.
  `Sheaf k P` is the covariant functor category from the partial order
  `P` to `ModuleCat k`, for an arbitrary field and arbitrary vector spaces.
  Morphisms are natural transformations.
* Definition 4.2.12 (p. 77) and Example 5.1.9 (p. 84) describe global
  sections as the limit, or degree zero. `Sections F` uses Mathlib's
  `ModuleCat.sectionsSubmodule F` directly. Its elements are families
  `s.val p` with `F.map (homOfLE h) (s.val p) = s.val q` for `h : p ≤ q`
  (`compatible`). This realizes the limit by the usual compatible subspace
  of the product. `mapSections` applies the morphism at each cell.
* Definitions 5.1.3, 5.1.5–7 (pp. 82–83) and 7.3.8 (p. 127) use
  precomposition with the carrier. This is `pull c F`, with `pullHom`
  on natural transformations. `pullSections` evaluates at the carrier,
  so `supp_pull` identifies the new nonzero cells with the inverse image
  of the old ones.
* `compact F` is the submodule cut out by finiteness of `supp s`, the set
  of nonzero cells. The geometric interpretation requires locally finite
  cells with compact closures. For finite complexes with compact cell
  closures this agrees with Definition 5.1.15 (p. 88) for projection to a
  point. For arbitrary locally finite complexes this is an extension.
  The cellwise vanishing test of that definition alone would allow even
  a constant nonzero family on an infinite discrete space. `mapCompact`
  restricts `mapSections` since linear maps preserve zero.

## Comparison and proof

The constructions give an elementary degree-zero comparison motivated by
Theorem 7.3.9 (pp. 127–128). The compact support and morphism comparisons
are derived here. No cohomology in positive degrees is involved.

`IsCarrier c` requires a surjective order map, finite fibres, lifting of
`c x ≤ p` to `x ≤ y` with `c y = p`, and connectivity within each fibre
under comparisons in either direction. The last condition says that a
predicate invariant along comparisons is constant. Surjectivity alone
would fail to relate two incomparable lifts of a single face.
`IsCarrier.orderIso` supplies the conditions for order isomorphisms.
`IsCarrier.comp` proves stability under composition. For connectivity,
first descend a predicate within the inner fibres. Lifting compares the
result at incident intermediate faces, so outer connectivity applies.

For `hc : IsCarrier c` the three linear equivalences are

* `hc.sectionsEquiv F` from sections of `F` to sections of `pull c F`,
* `hc.compactEquiv F` on their finite support subspaces,
* `hc.homEquiv F G` from morphisms `F ⟶ G` to all morphisms of the pullbacks.

`IsCarrier.descend` constructs a family on the coarse poset from a dependent
family constant along comparisons in each fibre. It uses heterogeneous
equality to compare values indexed by equal carriers. Connectivity gives
independence of the chosen lift. For sections, the map inside one fibre
is the identity. For morphisms, the two horizontal maps of the naturality
square inside one fibre are identities. Thus the same construction descends
both families. Lift each coarse incidence to check compatibility or
naturality. Surjectivity detects equality on the coarse poset, proving
uniqueness. Finally a finite set has finite inverse image by finiteness of
the fibres, and is the image of that inverse image by surjectivity. This
proves `IsCarrier.mem_compact_iff` and permits restriction in both directions.

The lemmas `sections_apply`, `compact_apply`, `hom_apply` in `IsCarrier`
evaluate the forward maps at `x` by the old value at `c x`. Their
`_symm_apply` counterparts evaluate the inverse at `c x` by the value at
any such `x`. The two `_natural` lemmas give the squares for a sheaf
morphism. All three `_comp` lemmas give the composite pullback formula,
including reindexing by order isomorphisms. These equations follow directly
from evaluation.
