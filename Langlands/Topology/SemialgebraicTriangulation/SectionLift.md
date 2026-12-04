# Lifting a triangulation through ordered continuous sections

## Setting

`L` is a finite abstract simplicial complex on `Fin m`. Its realization `|L|` is
`L.FiniteRealization` from `Langlands.Topology.FiniteSimplicialOpenStars`: nonnegative
vectors in `Fin m → ℝ` with coordinate sum `1` whose support (`positiveCoordinates`) is a
face of `L`. For a finite vertex set `τ`, the open simplex `O τ` is the set of points of
`|L|` whose support is exactly `τ`. The vertex point of a vertex `v` is `Pi.single v 1`.
For each finite vertex set `τ` there are `l τ` real functions `ζ τ j` on `|L|`, and
`S ⊆ |L| × ℝ`.

## Statement

`Langlands.Topology.SemialgebraicTriangulation.SectionLiftTriangulationStatement`
assumes the following for all faces `τ` of `L`:

1. each `ζ τ j` is continuous on the closure of `O τ`;
2. `j ↦ ζ τ j x` is strictly increasing for `x ∈ O τ`;
3. for every face `ρ ⊆ τ` of `L` and every `x ∈ O ρ`, the sets `{ζ τ j x}` and
   `{ζ ρ k x}` are equal;
4. for `j ≠ k` there is a vertex `v ∈ τ` with `ζ τ j` and `ζ τ k` different at the
   vertex point of `v`.

It also assumes that `S` is compact and is a union of cells. That is, let `x, y ∈ O τ`
and suppose `s - ζ τ j x` and `t - ζ τ j y` have the same sign for every `j`. Then
`(x, s) ∈ S` exactly when `(y, t) ∈ S`. The cells over `O τ` are the graphs of the
`ζ τ j` and the bands between consecutive graphs, including the two unbounded bands.

The conclusion: there are a finite abstract simplicial complex `K` on some `Fin N` and a
homeomorphism `h : K.FiniteRealization ≃ₜ S` with the following property. For every face
`σ` of `K` there is a finite vertex set `τ` of `L` such that `h` sends every point of the
open simplex of `σ` to a point `(x, t)` with `x ∈ O τ`. Moreover, the signs of the
numbers `t - ζ τ j x` are the same at all these points. So every open simplex of `K` is
sent into a single graph or band over a single open simplex of `L`.

The file states this proposition and does not prove it.

## Source

M. Coste, *An introduction to semialgebraic geometry* (literature ID
`coste-2002-introduction-semialgebraic-geometry`, SHA-256
`86dbd8733c84db3b6955a36921bd43599a98a82d76fb5f5c041c5a512b8f8a31`), proof of
Theorem 3.12, printed pp. 52–54 (PDF pp. 53–55).

In that proof, `g : |L| → π(S)` triangulates the projection of `S`, and the cylindrical
decomposition gives continuous functions `ξ` over each `g(open τ)`. By Lemma 3.5 these
extend continuously to `g(τ)`. Here the functions are pulled back to `|L|` through `g`
(`ζ τ j = ξ_j ∘ g`):

- hypothesis 1 is the continuous extension to the closed simplex;
- hypothesis 3 is parts 1 and 2 of Lemma 3.5, stated pointwise on `O ρ`;
- hypothesis 4 is property †, which Coste obtains by passing to the barycentric
  subdivision;
- the cell hypothesis says that `S` is a union of graphs and bands of the decomposition.

Coste then builds the complex as follows. Fix an order of the vertices of `L`. For a
function `ξ` over `τ = [b₀, …, b_d]` whose graph lies in `S`, take the simplex
`σ_ξ = [a₀, …, a_d]` with `aᵢ = (bᵢ, ξ(g(bᵢ)))`. A band of `S` between consecutive
functions `ξ < ξ'` gives the simplices `[a'₀, …, a'ᵢ, aᵢ, …, a_d]` with `aᵢ ≠ a'ᵢ`. The
map `h` is affine along vertical segments, onto the corresponding graph or band. The
complexes and maps over the faces of `L` glue to the required triangulation. Every open
simplex of this complex is sent into one graph or band over one open simplex of `L`.

The Lean statement isolates this construction from the polynomial data. It works in
barycentric coordinates on `|L|` rather than in `ℝⁿ`, and the triangulated set lies in
`|L| × ℝ`.
