# Barycentric subdivision of a finite simplicial complex

`Langlands.Topology.SemialgebraicTriangulation.BarycentricSubdivisionStatement` says
that every finite abstract simplicial complex `L` on `Fin m` has a subdivision with two
properties.

The subdivision is a finite abstract simplicial complex `L'` on some `Fin m'` with a
homeomorphism `φ` from the barycentric realization of `L'` to that of `L`. Realizations
are `AbstractSimplicialComplex.FiniteRealization` from
`Langlands.Topology.FiniteSimplicialOpenStars`: nonnegative coordinate vectors with sum
`1` whose support (`positiveCoordinates`) is a face. The open simplex of a finite vertex
set `σ` is the set of points whose support is exactly `σ`. For every face `σ` of `L'`
there is a finite vertex set `τ` of `L` such that:

1. `φ` sends the open simplex of `σ` into the open simplex of `τ`;
2. for some vertex `v ∈ σ`, `φ` sends the vertex point of `v` (the point
   `Pi.single v 1`) into the open simplex of `τ`.

The file states this proposition and does not prove it.

## Source

M. Coste, *An introduction to semialgebraic geometry* (literature ID
`coste-2002-introduction-semialgebraic-geometry`, SHA-256
`86dbd8733c84db3b6955a36921bd43599a98a82d76fb5f5c041c5a512b8f8a31`):

- §3.2.1, printed p. 51 (PDF p. 52), defines the barycentric subdivision `K'` of a finite
  simplicial complex `K` in `ℝⁿ`. Its simplices are the simplices `[σ̂₀, …, σ̂_d]`, where
  `σ̂` is the barycenter of `σ` and `σ₀ ⊊ ⋯ ⊊ σ_d` is a chain of simplices of `K`. The
  realizations satisfy `|K'| = |K|`.
- The proof of Theorem 3.12, printed p. 52 (PDF p. 53), uses this fact: if `τ₁` is a
  simplex of `K'` whose open simplex lies in the open simplex of `τ`, then the barycenter
  `τ̂` is a vertex of `τ₁`.

The Lean statement is the abstract-complex form of these facts. One choice of `L'` has
the faces of `L` as vertices, reindexed by a finite ordinal, and the chains of faces of
`L` as faces. `φ` is then the linear extension of the map sending the vertex of a face
to its barycenter. For a chain `σ` with largest member `τ`, property 1 holds because the
image of the open simplex of `σ` has support `τ`. Property 2 holds with `v` the vertex of
`τ`, whose image is the barycenter of `τ`. The statement asks only for some subdivision
with these properties.

The triangulation of compact real algebraic sets uses property 2 to make any two distinct
continuous root functions over an open simplex differ at a vertex of that simplex.
This is property † in the proof of Theorem 3.12.
