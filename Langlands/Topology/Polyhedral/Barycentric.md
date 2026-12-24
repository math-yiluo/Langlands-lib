# Derived and barycentric subdivisions of finite polytopal complexes

Import `Langlands.Topology.Polyhedral.Barycentric`. All names below are relative
to `Langlands.Topology.Polyhedral`. The file builds on the complexes, faces,
refinements, carriers and restrictions of `Langlands.Topology.Polyhedral.Basic`:
a finite complex `K : Complex V` in a finite-dimensional real normed space `V`,
its closed faces `F : K.Face` ordered by inclusion, the relatively open face
`F.region`, and `Refines L K` with its carrier map `Refines.carrier`.

The construction is the derived subdivision of a cell complex, as in the
piecewise-linear topology literature (for example C. P. Rourke and
B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer 1972,
Chapter 2): choose a point in the relative interior of every face and take the
simplices spanned by the chosen points of the chains of faces. The barycentric
subdivision is the derived subdivision at the barycentres of the faces. The
proofs below are written directly for polytopal complexes in the form of
`Basic` and do not use a simplicial-complex library.

## Main definitions

* `openHull b s`, for a family `b : ι → V` and a finite set `s` of indices: the
  convex combinations of the points `b i`, `i ∈ s`, with all weights strictly
  positive.
* `Complex.derived K b hb`, for `b : K.Face → V` and `hb : ∀ F, b F ∈ F.region`:
  the complex whose closed cells are the sets `convexHull ℝ (b '' σ)` for the
  nonempty finite chains `σ` of faces of `K`.
* `barycentre A`: the average of the extreme points of `A` when these are
  finitely many (and the junk value `0` otherwise). Faces of a complex have
  finitely many extreme points (`Complex.Face.vertices_finite` in `Basic`), so
  for them it is the usual barycentre of the vertices.
* `Complex.barycentric K`: the derived complex
  `K.derived (fun F => barycentre F.val) (fun F => F.barycentre_mem)`.

## Main results

For a choice `b` with `hb : ∀ F, b F ∈ F.region`, a cell `C` of
`K.derived b hb` and a chain `σ` with `C.val = convexHull ℝ (b '' σ)`:

* `derived_refines`: `Refines (K.derived b hb) K`.
* `derived_region`: the open cell `C.region` is `openHull b σ`.
* `derived_carrier`: the carrier of `C` is the largest face of `σ`.
* `derived_extremePoints`: the vertices of `C` are exactly the points `b G`,
  `G ∈ σ`.
* `affineIndepOn_chain`: the points `b G`, `G ∈ σ`, are affinely independent
  (`AffineIndepOn ℝ b σ`), so `derived_affineIndepOn`: every cell is a simplex,
  its set of vertices being affinely independent; and `derived_dim`:
  `C.dim + 1 = σ.card`.
* `derived_le_iff`: for cells `C`, `D` with chains `σ`, `τ`, `C ≤ D ↔ σ ⊆ τ`,
  and `derived_chain_unique`: the chain of a cell is unique. Thus the faces of
  the derived complex correspond bijectively and order-isomorphically to the
  nonempty chains of faces of `K`.
* `derived_restrict`: restricting the derived complex to the closed face `F`
  gives the derived complex of `K.restrict F.val` for the same points:
  `(K.derived b hb).restrict F.val = (K.restrict F.val).derived (b ∘ K.inclusion F.val) _`.

The barycentric versions are `Complex.Face.barycentre_mem`
(`barycentre F.val ∈ F.region`), `mem_barycentric_cells`,
`barycentric_refines`, `barycentric_region`, `barycentric_carrier`,
`barycentric_extremePoints`, `barycentric_affineIndepOn`, `barycentric_dim`,
`barycentric_le_iff` and `barycentric_restrict`
(`K.barycentric.restrict F.val = (K.restrict F.val).barycentric`). Together
they say that `K.barycentric` is a triangulation of `K`, compatible with
restriction to every closed face, whose cell for the chain `σ` is carried by
the largest face of `σ` and has dimension `σ.card - 1`.

## Proofs

*Open hulls.* `exists_weights_of_mem_convexHull` and
`exists_openHull_of_mem_convexHull` show that a point of `convexHull ℝ (b '' s)`
lies in `openHull b r` for the subset `r ⊆ s` of indices with positive weight.
`openHull_openSegment` places a point strictly between points of `openHull b r`
and `openHull b s` in `openHull b (r ∪ s)`. `mem_openHull_insert` splits off
one index `i ∉ s` when `s` is nonempty: a point of `openHull b (insert i s)` is a
point of the open segment from `b i` to a point of `openHull b s`. For `s = ∅`
the open hull `openHull b ∅` is empty, and instead `mem_openHull_singleton` gives
`openHull b {i} = {b i}`. `openHull_subset_intrinsicInterior`
shows that positive combinations lie in the relative interior of the convex
hull: such a point `x` lies on an open segment from a relative interior point
`q` of the hull to another point of the hull (subtract half the smallest weight
of `x` times the weights of `q`), and Mathlib's open-segment lemma for relative
interiors of convex sets applies. For a convex set `A`, a point `p` of its
relative interior and points `y`, `z` of `A` outside its relative interior,
`eq_of_mem_openSegment` shows that the open segments from `p` to `y` and from
`p` to `z` can meet only if `y = z`. Otherwise both endpoints lie on one ray
from `p`, and the nearer one lies strictly between `p` and the farther one,
which belongs to `A`; hence the nearer one is in the relative interior
(`mem_intrinsicInterior_of_smul_sub`), a contradiction.

*Open hulls of chains.* `openHull_subset_region`: the open hull of a chain with
top `F` lies in `F.region`. If the chain is `{F}`, its open hull is `{b F}` and
`b F ∈ F.region` by hypothesis. Otherwise the rest of the chain is nonempty, and
splitting off the top with `mem_openHull_insert` places the point on an open
segment from `b F ∈ F.region` to a point of `F.val`; such a segment stays in the
relative interior (`Face.openSegment_subset_region`). `openHull_split` refines
this for a chain whose rest is nonempty: the second endpoint lies in the open
hull of the rest, hence in the open face of the top of the rest, so it lies in
`F.val` but outside `F.region`.

The key lemma `openHull_inj` states that the open hulls of two different chains
are disjoint. Its proof is a strong induction on the first chain. A common
point lies in the open faces of both tops, so the tops agree
(`Face.eq_of_mem`); call the common top `F`. The cases depend on whether the
rest of each chain is empty, that is, whether the chain is `{F}`
(`eq_singleton_of_erase`).

* If both chains are `{F}`, they coincide.
* If exactly one chain is `{F}`, the common point is `b F`. By
  `openHull_split` for the other chain, `b F` lies on an open segment from
  `b F` to a point outside `F.region`. By `left_mem_openSegment_iff` that point
  is `b F` itself, which lies in `F.region`. This is a contradiction.
* If neither rest is empty, `openHull_split` writes the point on open segments
  from `b F` to points `y`, `z` of `F.val` outside `F.region`.
  `eq_of_mem_openSegment` shows `y = z`. The induction hypothesis then applies
  to the two chains without their top.

No affine independence is used here.

*Covering.* `exists_chain` proves by well-founded induction on faces that every
point `x` of `F.region` lies in the open hull of a chain topped by `F`. If
`x = b F`, the chain `{F}` works. Otherwise, by compactness of `F.val`, the ray
from `b F` through `x` has a last point in `F.val`, at or beyond `x`. That point
lies in the open face of some `G ≤ F`, and `G ≠ F` by `extend_ray`, since
otherwise the ray would continue inside `F.val`. In particular the last point is
not `x`, so `x` lies strictly between `b F` and it. The induction
hypothesis gives a chain topped by `G` for that point, and adding `F` on top
gives a chain for `x` by `mem_openHull_insert`.

*The derived complex.* The cells of `derived` are nonempty, convex and compact.
Two cells meet in an extreme subset of each: if a point of the intersection lies
strictly between two points `u`, `v` of the first cell, write `u`, `v` and the
point in open hulls of subchains (`exists_openHull_of_mem_convexHull`);
`openHull_openSegment` and `openHull_inj` show that the index sets of `u` and
`v` lie in the second chain, so `u` and `v` lie in the second cell. Each point
of a cell lies in the open hull of a subchain, which lies in the relative
interior of the corresponding cell (`openHull_subset_intrinsicInterior`).
`derived_region` identifies the relative interior of the cell of `σ` with
`openHull b σ`: a relative interior point lies in `openHull b ρ` for some
`ρ ⊆ σ`; for `G ∈ σ`, extending the segment from `b G` past the point
(`extend_segment`) to a point of the cell, which lies in some `openHull b ρ'`,
puts the point in `openHull b ({G} ∪ ρ')` by `openHull_openSegment`, so
`ρ = {G} ∪ ρ'` by `openHull_inj` and `G ∈ ρ`. Conversely `openHull b σ` lies in
the relative interior by `openHull_subset_intrinsicInterior`. The support is
that of
`K` by `exists_chain` and `convexHull_subset_face`, which gives
`derived_refines`, and `derived_carrier` follows from
`openHull_subset_region` and `Refines.carrier_eq`. In `derived_extremePoints`
the vertices of the convex hull of `b '' σ` lie in `b '' σ`
(`extremePoints_convexHull_subset`); conversely, if `b G` lies on an open
segment between two points of the cell, `openHull_openSegment` and
`openHull_inj` show that both endpoints have open hull index set `{G}`, so both
equal `b G`.

*Simplices.* `Face.mem_of_mem_affineSpan`: a point of the closed face `F` in the
affine span of a smaller face `G` lies in `G`, by extending a segment past a
relative interior point of `G` to a point of `G` and using that `G` is
extreme in `F`. In `affineIndepOn_chain`, by strong induction on the chain, let
`F` be its top. If the rest of the chain is empty, the affine span of the other
chosen points is empty. Otherwise let `G` be the top of the rest; its closed
face contains all other chosen points. If `b F` were in the affine span of
`G.val`, it would lie in `G.val`, so `F ≤ G` by `Face.le_of_mem` and `F = G`,
which is impossible. So `AffineIndepOn.insert` applies. `derived_dim` then follows from
`AffineIndepOn.finrank_vectorSpan_image` and `affineSpan_convexHull`.
In `derived_le_iff`, if `C ≤ D` then `C.val` is extreme in `D.val`, so the
vertices of `C` are vertices of `D`
(`IsExtreme.extremePoints_subset_extremePoints`); with `derived_extremePoints`
and the injectivity of `b` (`injective_of_mem_region`, since distinct open
faces are disjoint) this gives `σ ⊆ τ`. Conversely `σ ⊆ τ` gives `C.val ⊆ D.val`
by monotonicity of the convex hull.

*Restriction.* In `derived_restrict` a chain of the restricted complex is mapped
to `K` by the order embedding `K.inclusion F.val`. Conversely, if a derived cell
lies in `F.val`, each chosen point `b G` of its chain lies in `F.val`, so
`G ≤ F` by `Face.le_of_mem`, and the chain comes from the restricted complex.

*Barycentres.* `Complex.Face.barycentre_mem` writes the barycentre as the
positive combination of the vertices with equal weights and applies
`openHull_subset_intrinsicInterior` and `Face.hull_vertices`; the set of
vertices is nonempty since its convex hull is the nonempty face.
