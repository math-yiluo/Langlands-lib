# The lifted complex over ordered sections

The module `Langlands.Topology.SemialgebraicTriangulation.SectionLift.Complex` builds,
for section data `D` (module `SectionLift.Sections`) over a finite abstract simplicial
complex `L` on `Fin m`, a finite abstract simplicial complex `D.liftComplex` triangulating
the region between the sections, and a continuous map from its realization to `|L| × ℝ`.

## The complex

- `D.LiftVertex` is the type of pairs `⟨v, r⟩` of a vertex `v` of `L` and an index `r`
  of a section over the face `{v}`. Its height `D.ht ⟨v, r⟩` is the value of that
  section at the vertex point `e_v`; the heights over a fixed `v` are strictly increasing
  in `r` (`ht_strictMono`).
- `D.vertexZ τ i v` is the value of the `i`-th section over `τ` at `e_v`. For `v ∈ ρ`,
  these values are heights over `v` through an index map moving by steps `0` or `1`
  (`exists_row_index`, from `exists_restrictMap`), so no height over `v` lies strictly
  between two consecutive sections over `ρ` (`ht_le_or_le`).
- The staircase set `D.gen τ j k c` consists of the lifted vertices over `v ∈ τ` at the
  height `vertexZ τ j v` when `v ≤ c` and at the height `vertexZ τ k v` when `c ≤ v`.
- `D.liftComplex` has as faces the nonempty subsets of the staircase sets `gen τ j k c`
  with `τ` a face of `L`, `j, k < l τ` and `k = j` or `k = j + 1`. Every singleton is a
  face (take `τ = {v}`). For `k = j + 1` these are the simplices of the standard
  triangulation of the prism between two consecutive sections over `τ` (with vertices
  identified where the two sections meet at a vertex point); for `k = j` they are the faces
  of the simplex whose vertices lie on the graph of one section.

## The map

For a point `μ` of the realization of `D.liftComplex`:

- `D.projVec μ v = ∑ r, μ ⟨v, r⟩` adds the coordinates over each vertex of `L`;
  `D.proj μ` is this point of `|L|`, and its support is the image of the support of `μ`
  (`positiveCoordinates_projVec`);
- `D.meanHt μ = ∑ w, μ w * ht w` is the weighted mean height;
- `D.liftMap μ = (proj μ, sectionInterp (proj μ, meanHt μ))`.

So `liftMap` is the affine map `μ ↦ (proj μ, meanHt μ)`, which places each lifted vertex
`⟨v, r⟩` at the point `(e_v, ht ⟨v, r⟩)` of `|L| × ℝ`, followed by the fibrewise
interpolation `(x, s) ↦ (x, Ψ(x, s))` of `SectionLift.Sections`, which carries the node
`avgZ ρ i x` to the value `ζ ρ i x` for `x ∈ O ρ`. The node `avgZ ρ i x` is the height at
`x` of the simplex spanned by the points of the `i`-th section over the vertices of `ρ`.
These nodes are strictly increasing in `i`, so `Ψ(x, ·)` maps each vertical segment
`{x} × [avgZ ρ i x, avgZ ρ (i + 1) x]` between consecutive such simplices affinely onto
`{x} × [ζ ρ i x, ζ ρ (i + 1) x]`.

## Results

- `continuous_liftMap`: the map is continuous.
- `exists_gen_of_mem`: the support of `μ` lies in a staircase set `gen ρ j k c` over the
  face `ρ` of `L` whose open simplex contains `proj μ`, with `j, k < l ρ` and `k = j` or
  `k = j + 1`. Indeed, the support lies in some `gen τ j k c` with `ρ ⊆ τ`, and the
  restriction of indices from `τ` to `ρ` (`exists_restrictMap`) turns this into a
  staircase set over `ρ`.
- `meanHt_mem_Icc`: the mean height lies between `avgZ ρ 0 (proj μ)` and
  `avgZ ρ (l ρ - 1) (proj μ)`. The proof writes `meanHt μ - avgZ ρ i (proj μ)` as
  `∑ w, μ w * (ht w - vertexZ ρ i w.1)` (`meanHt_sub_avgZ`), whose terms have constant
  sign on a staircase set (`vertexZ_le_ht`, `ht_le_vertexZ`).
- `sign_liftMap_sub`: the sign of `(liftMap μ).2 - ζ ρ i (proj μ)` is the sign of
  `meanHt μ - avgZ ρ i (proj μ)` (by `sign_interp_sub`).
- `sign_liftMap_eq`: two points `μ`, `μ'` with the same support have projections in the
  same open simplex `O ρ`, and the signs of `(liftMap μ).2 - ζ ρ i (liftMap μ).1` and
  `(liftMap μ').2 - ζ ρ i (liftMap μ').1` agree for every `i`. By the formula above,
  each of these signs is the sign of a sum `∑ w, μ w * d w` whose terms `d w` have
  constant sign on the common support (`sign_sum_mul_eq_of_nonneg`,
  `sign_sum_mul_eq_of_nonpos`).

## Provenance

The construction follows the proof of Theorem 3.12 in M. Coste, *An introduction to
semialgebraic geometry* (literature ID `coste-2002-introduction-semialgebraic-geometry`),
printed pp. 52–54. Coste fixes a total order of the vertices, lifts the vertices `bᵢ` of
each simplex to the points `aᵢ`, `a'ᵢ` on the graphs of the sections, and triangulates the
band between consecutive sections `ξ < ξ'` by the simplices `[a'₀, …, a'ᵢ, aᵢ, …, a_d]`.
After reversing the vertex order and identifying coincident lifted vertices, these are the
images under the placement `⟨v, r⟩ ↦ (e_v, ht ⟨v, r⟩)` of the staircase sets
`gen τ j (j + 1) c` whose cut `c` is a vertex of `τ` (the cut `c = bᵢ` gives the simplex
with index `i`). The other natural-number cuts give faces of these simplices: a cut
strictly between two consecutive vertices of `τ` gives a common face of the two adjacent
simplices, and a cut below or above all vertices of `τ` gives the graph simplex of the
upper or of the lower section. The sets `gen τ j j c` are the graph simplices. Coste's
map sends each vertical segment `[∑ λᵢ aᵢ, ∑ λᵢ a'ᵢ]` affinely onto the segment between
the two sections over the corresponding base point (printed p. 53). With the base
triangulation `g` of the source replaced by the identity of `|L|`, this is the map
`liftMap` on the segments described above.

The organization differs from the source. Coste builds a complex and a map for each simplex
of `L`, from the graphs and bands contained in the set being triangulated, and glues them
along faces. Here `D.liftComplex` contains the staircase simplices over all faces and all
sections, and `liftMap` is a single continuous map on its realization; the subcomplex over
the set being triangulated is selected in
`Langlands.Topology.SemialgebraicTriangulation.SectionLiftProof`.
