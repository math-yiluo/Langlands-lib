# Open simplices, compactness and relabelling of finite barycentric realizations

The module `Langlands.Topology.SemialgebraicTriangulation.SectionLift.Realization`
collects facts about the barycentric realization `K.FiniteRealization` of a finite
abstract simplicial complex `K` on a finite vertex type `V`, as defined in
`Langlands.Topology.FiniteSimplicialOpenStars`: the vectors `x : V → ℝ` with nonnegative
coordinates of sum `1` whose support `positiveCoordinates x` is a face of `K`.

## Definitions

- `openSimplex K τ`: the points whose support is exactly `τ`.
- `vertexPoint K v`: the point `Pi.single v 1` (`vertexPoint_val`), which lies in
  `openSimplex K {v}`.
- `baryVec τ`: the barycenter of a nonempty finite set `τ`.
- `pushVertices ι y`: the transport of coordinates on `Fin N` along a map
  `ι : Fin N → W`.

## Results

- `openSimplex_nonempty`: the open simplex of a face is nonempty.
- `isPreconnected_openSimplex`: an open simplex is convex, hence preconnected.
- `mem_closure_openSimplex_iff`: for a face `τ`, a point lies in the closure of
  `openSimplex K τ` exactly when its support is contained in `τ`. One direction
  (`mem_closure_openSimplex`) uses the segment from the point to the barycenter of `τ`
  (`segment_mem_openSimplex`); the other (`closure_openSimplex_subset`) holds because
  the vanishing of the coordinates outside `τ` is a closed condition.
- `closure_openSimplex_mono`, `vertexPoint_mem_closure`: closures of open simplices of
  faces are monotone, and contain the vertex points of their vertices.
- `isClosed_realizationSet`, `isCompact_realizationSet`, and the instance
  `compactSpace_finiteRealization`: the realization is a closed subset of the cube
  `[0, 1]^V`, hence compact.
- `exists_relabel`: let `F` be a family of nonempty finite subsets of a finite type `W`,
  closed under passing to nonempty subsets. Then there are a finite abstract simplicial
  complex `K` on some `Fin N` and a continuous injective map `g` from its realization to
  `W → ℝ` whose image is exactly the set of nonnegative vectors of sum `1` with support in
  `F`, such that the support of `g y` depends only on the support of `y`. The vertices of
  `K` enumerate the `w` with `{w} ∈ F`, and `g = pushVertices ι`.

## Provenance

These are standard facts about geometric realizations of finite simplicial complexes,
written for this proof; `exists_relabel` replaces the vertex type of a subcomplex by a
finite ordinal, as the target statement asks for a complex on `Fin N`.
