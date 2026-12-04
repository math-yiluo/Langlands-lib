# Lifting a triangulation through ordered continuous sections: the proof

`Langlands.Topology.SemialgebraicTriangulation.sectionLiftTriangulation` proves
`Langlands.Topology.SemialgebraicTriangulation.SectionLiftTriangulationStatement`
(module `Langlands.Topology.SemialgebraicTriangulation.SectionLift`) as stated, with no
further hypotheses. Let `L` be a finite abstract simplicial complex on `Fin m` and let the
functions `ζ τ j` satisfy the four hypotheses of the statement. Then every compact union
`S ⊆ |L| × ℝ` of cells (graphs of the `ζ τ j` over the open simplices `O τ` and bands
between consecutive graphs) is homeomorphic to the barycentric realization of a finite
abstract simplicial complex `K` on some `Fin N`. Moreover, each open simplex of `K` is
sent into a single cell over a single open simplex of `L`.

## Structure of the proof

The hypotheses on the sections are bundled as `SectionData m`
(`SectionLift.Sections`); the vertex-point hypothesis is restated with
`vertexPoint L v`, whose coordinates are `Pi.single v 1`. The theorem then follows from
`SectionData.exists_triangulation`, which works with a predicate
`SectionData.IsCellUnion S` that is the cell hypothesis of the statement.

The helper modules provide:

- `SectionLift.Complex`: the lifted complex `D.liftComplex`, triangulating the region
  between the sections by staircase simplices, and the continuous map `D.liftMap` from
  its realization to `|L| × ℝ`. It also proves `sign_liftMap_eq`: on each open simplex of
  the lifted complex, the image lies over one open simplex `O ρ` of `L` and has constant
  signs relative to the sections over `ρ`;
- `SectionLift.Injective`: `liftMap_injective`;
- `SectionLift.Surjective`: `exists_liftMap_eq`, every `(x, t)` with `t` between the
  first and the last section over the face of `x` is in the image;
- `SectionLift.Realization`: open simplices and their closures, compactness of finite
  realizations, and `exists_relabel`.

This module adds the following.

1. `mem_Icc_of_mem`: if `(x, t) ∈ S` with `x ∈ O ρ`, then `l ρ > 0` and `t` lies between
   `ζ ρ 0 x` and `ζ ρ (l ρ - 1) x`. Since `S` is compact, its heights are bounded by
   some `B`. If `l ρ = 0`, every height `t'` gives the same (empty) sign data as `t`, so
   `(x, B + 1) ∈ S` by the cell hypothesis, a contradiction. If `t < ζ ρ 0 x`, every
   `t' ≤ t` has the same signs (all negative), and `t' = min t (-B - 1)` gives a
   contradiction; the case above the last section is symmetric.
2. `liftMap_mem_of_cell`: if `S` is a union of cells and contains the image of a point of
   the lifted complex, then it contains the image of every point with the same support.
   This follows from `sign_liftMap_eq` and the cell hypothesis.
3. `sFaces S`: the faces of the lifted complex whose closed simplices are mapped into `S`.
   This family is closed under passing to nonempty subsets (`sFaces_lower`). By
   `mem_sFaces`, the support of any point mapped into `S` belongs to it. That point's open
   simplex is mapped into `S` by step 2, its closed simplex is the closure of the open
   simplex (`mem_closure_openSimplex`), and `S` is closed while `liftMap` is continuous.
4. `exists_relabel` turns `sFaces S` into a finite abstract simplicial complex `K` on
   some `Fin N`, with a continuous injective map `g` from its realization onto the points
   of the lifted realization with support in `sFaces S`. The composite
   `φ = liftMap ∘ g : |K| → S` is continuous and injective. It is surjective: a point
   `(x, t) ∈ S` lies between the extreme sections (step 1), hence equals `liftMap μ` for
   some `μ` (`exists_liftMap_eq`), and the support of `μ` is in `sFaces S` (step 3).
   Since `|K|` is compact and `S` is Hausdorff, `φ` is a homeomorphism
   (`Continuous.homeoOfEquivCompactToT2`).
5. For a face `σ` of `K`, choose a point `y₀` of its open simplex
   (`openSimplex_nonempty`) and let `τ` be the face of `L` whose open simplex contains
   the projection of `φ y₀`. All points of the open simplex of `σ` have images under `g`
   with the same support (last clause of `exists_relabel`). By `sign_liftMap_eq`, their
   images under `φ` lie over `O τ` and have the same signs relative to the sections
   over `τ` as `φ y₀`.

## Relation to the literature

The statement isolates the lifting step in the proof of Theorem 3.12 of M. Coste, *An
introduction to semialgebraic geometry* (literature ID
`coste-2002-introduction-semialgebraic-geometry`, SHA-256
`86dbd8733c84db3b6955a36921bd43599a98a82d76fb5f5c041c5a512b8f8a31`), printed pp. 52–54
(PDF pp. 53–55). There the base is triangulated by a homeomorphism `g : |L| → π(S)`, and
the sections are functions `ξ` on the sets `g(O τ)`; the functions `ζ τ j` of the
statement play the role of the `ξ ∘ g`. For a simplex `τ = [b₀, …, b_d]`, Coste lifts the
vertices to the graphs, `aᵢ = (bᵢ, ξ(g(bᵢ)))`. He triangulates the graph of `ξ` by
`[a₀, …, a_d]`, and the band between consecutive sections `ξ < ξ'` by the simplices
`[a'₀, …, a'ᵢ, aᵢ, …, a_d]` for a fixed total order `b₀ < … < b_d` of the vertices. His
map sends each vertical segment `[∑ λᵢ aᵢ, ∑ λᵢ a'ᵢ]` affinely onto
`[(y, ξ(y)), (y, ξ'(y))]`, where `y = g(∑ λᵢ bᵢ)` (printed p. 53). The complexes and
maps over the simplices of `L` are then glued along faces.

The Lean proof uses the same simplices and the same map:

- A point `μ` of the lifted complex has the position `(proj μ, meanHt μ)` in `|L| × ℝ`,
  the barycentric combination of the points `(e_v, ht ⟨v, r⟩)` on the graphs over the
  vertex points. The vertices of `L` are ordered as elements of `Fin m`, and the cut
  `c` of a staircase set `gen τ j k c` is an arbitrary natural number: the set puts the
  lifted vertices over the vertices `v ≤ c` of `τ` on the `j`-th section and those over
  `v ≥ c` on the `k`-th section. When `k = j` it is the lifted graph simplex
  `[a₀, …, a_d]` of the `j`-th section. When `k = j + 1` and the cut is a vertex `bᵢ` of
  `τ = [b₀, …, b_d]` (`b₀ < … < b_d`), it is, after reversing the vertex order and
  identifying coincident lifted vertices, Coste's simplex `[a'₀, …, a'ᵢ, aᵢ, …, a_d]` in
  the decomposition of printed p. 54, where `i` ranges over all indices. (If the two
  sections take the same value at `bᵢ`, the two lifted vertices over `bᵢ` coincide and the
  set has one element fewer; the decomposition of printed p. 53 omits these indices by the
  condition `aᵢ ≠ a'ᵢ`.) The other cuts give faces of these simplices: a cut strictly
  between `bᵢ` and `bᵢ₊₁` gives a common face of the simplices with cuts `bᵢ` and `bᵢ₊₁`,
  and a cut below or above all vertices of `τ` gives the lifted graph simplex of the upper
  or of the lower section.
- `liftMap μ = (x, Ψ(x, s))` with `x = proj μ` and `s = meanHt μ`. For `x ∈ O ρ`,
  `Ψ(x, ·)` is the piecewise affine interpolation sending the node `avgZ ρ i x`, the
  height at `x` of the `i`-th lifted graph simplex, to `ζ ρ i x`. These nodes are strictly
  increasing, so on each vertical segment `{x} × [avgZ ρ i x, avgZ ρ (i + 1) x]` between
  consecutive graph simplices, `Ψ(x, ·)` is the affine map onto
  `[ζ ρ i x, ζ ρ (i + 1) x]`. This is Coste's map, with `g` the identity of `|L|`.

The formal construction is organized differently in four respects:

- `Ψ` is a single function on all of `|L| × ℝ`, constant below the first and above the
  last node, and `liftMap` is a single map on the whole lifted complex. Continuity of `Ψ`
  (`continuous_sectionInterp`) is proved on the finitely many closed sets
  `closure (O τ) × ℝ`, using the compatibility over faces `interpOver_eq`; this takes the
  place of Coste's gluing of the maps over the simplices of `L`;
- the lifted complex contains the staircase simplices over all faces of `L` and all
  sections, whether or not they lie in `S`, and the subcomplex for `S` is selected
  afterwards as the faces whose closed simplices are mapped into `S` (`sFaces S`);
- injectivity and surjectivity of `liftMap` are proved directly (`SectionLift.Injective`,
  `SectionLift.Surjective`);
- the inverse is continuous because `|K|` is compact and `S` is Hausdorff.

The hypothesis that distinct sections differ at some vertex point (Coste's property †,
obtained there by barycentric subdivision) is used to make the vertex averages
`avgZ τ i` of consecutive sections strictly increasing on `O τ` (`avgZ_strictMono`). This
in turn makes `Ψ(x, ·)` strictly increasing between the extreme nodes.

## Dependencies

The proof imports the statement module
`Langlands.Topology.SemialgebraicTriangulation.SectionLift` and the helper modules
`Langlands.Topology.SemialgebraicTriangulation.SectionLift.Interpolation`,
`.Realization`, `.Sections`, `.Complex`, `.Injective` and `.Surjective`. These rely on
`Langlands.Topology.FiniteSimplicialOpenStars` and Mathlib. The only axioms used are
`propext`, `Classical.choice` and `Quot.sound`.
