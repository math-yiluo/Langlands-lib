# A finite family of split factors of the adelic point group

## Abstract splitting

Let `A` be a topological group, `I` a finite index type, and `L i` (`i ∈ I`) groups with
topologies. Let `proj i : A → L i` and `inc i : L i → A` be continuous homomorphisms such that
`inc i x` and `inc j y` commute for `i ≠ j` (`hpair`).

* `projectFactors`: the continuous homomorphism `A → ∏ i, L i` with components `proj i`.
* `insertFactors`: the continuous homomorphism `∏ i, L i → A` sending a tuple to the product
  of its inserted coordinates (`MonoidHom.noncommPiCoprod`). On a tuple with a single
  nontrivial coordinate it is the insertion of that coordinate (`insertFactors_single`).
* `awayFactors`: the kernel of `projectFactors`, that is the subgroup of points `g` with
  `proj i g = 1` for all `i` (`mem_awayFactors`).

Two further hypotheses are used below:

* `hproj`: `proj j (inc i x)` is `x` for `j = i` and `1` for `j ≠ i`;
* `haway`: `inc i x` commutes with every `z ∈ A` such that `proj i z = 1`.

Under `hproj`, `projectFactors ∘ insertFactors` is the identity (`project_insertFactors`,
checked on tuples with a single nontrivial coordinate). Under `haway`, every inserted tuple
commutes with every point of `awayFactors` (`commute_insertFactors_away`). Under both,
`splitFactors` is the isomorphism of topological groups

`(∏ i, L i) × awayFactors → A`, `(z, r) ↦ insertFactors z · r`
(`splitFactors_apply`),

whose inverse sends `g` to its coordinate tuple and to
`(insertFactors (projectFactors g))⁻¹ · g`. `project_splitFactors` records that the coordinate
tuple of `splitFactors (z, r)` is `z`.

`right_invariant_insertFactors`: a function `w : A → ℂ` with `w (g · inc i x) = w g` for all
`g`, `i`, `x` satisfies `w (a · insertFactors z) = w a` for all `a` and all tuples `z`.

## Adelic points

Let `G` be an affine group scheme over a number field `F`.

* `infinite_of_finitePlace`: a point inserted at a finite place (`ofPlace`) has trivial
  archimedean component.
* `finitePlace_of_infinite`: an inserted archimedean point (`ofInfinite`) has trivial component
  at every finite place.
* `commute_infinite_of_projection_one`: an inserted archimedean point commutes with every
  adelic point whose archimedean component is trivial.

For a finite set `places` of finite places, the index type `Option places` uses `none` for the
archimedean coordinate and `some p` for the finite coordinate at `p`. `SelectedGroup` is the
archimedean group `G(F_∞)` at `none` and `G(F_p)` at `some p`, with the group structure and
topology of these groups. Second countability is provided when `G` is locally of finite type
over `F`, and local compactness when moreover the groups `G(F_v)` at the finite places are
locally compact. When `G` is locally of finite type and the measures given on the factors are
Haar measures, `selectedMeasure` is a Haar measure on each factor. `selectedProjection` and
`selectedInsertion` are the corresponding projections (`infinite`, `atPlace`) and insertions
(`ofInfinite`, `ofPlaceContinuous`), and `selectedMeasure` selects a given measure on each
factor.

* `selectedProjection_insert`: the projection at an index of a point inserted at the same index
  is that point.
* `selectedProjection_insert_of_ne`: the projection at an index of a point inserted at a
  different index is trivial.
* `selectedInsertion_commute_of_one`: a point inserted at an index commutes with every adelic
  point whose projection at that index is trivial (`commute_infinite_of_projection_one` at the
  archimedean index, `IsotypicTrace.ofPlace_mul_comm` at a finite place).

These are the hypotheses `hproj` and `haway` of the abstract splitting for the selected
factors. The construction extends the single-coordinate splitting of the Library module
`IsotypicTrace.PlaceProduct` to finitely many coordinates.
