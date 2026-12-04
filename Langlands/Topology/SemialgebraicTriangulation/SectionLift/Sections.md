# Ordered sections over the faces of a finite simplicial complex

The module `Langlands.Topology.SemialgebraicTriangulation.SectionLift.Sections` bundles
the data and hypotheses of
`Langlands.Topology.SemialgebraicTriangulation.SectionLiftTriangulationStatement` and
builds a continuous interpolation of the sections.

## Section data

The structure `SectionData m` consists of a finite abstract simplicial complex `L` on
`Fin m`, numbers `l τ`, and functions `ζ τ j : |L| → ℝ` for `j < l τ`, satisfying for
faces `τ` of `L`:

- `cont`: each `ζ τ j` is continuous on the closure of the open simplex `O τ`;
- `mono`: `j ↦ ζ τ j x` is strictly increasing for `x ∈ O τ`;
- `restrict`: for a face `ρ ⊆ τ` and `x ∈ O ρ`, the values `ζ τ j x` and `ζ ρ k x` form the
  same set;
- `sep`: two distinct functions over `τ` differ at the vertex point of some vertex of
  `τ`.

These are the hypotheses of the target statement, with `O τ` written as `openSimplex L τ`
and the vertex point as `vertexPoint L v`. `D.Z τ i` is `ζ τ i` for `i < l τ` and `0`
otherwise.

## Restriction of indices

- `exists_restrict_index`: over the closure of `O ρ`, for a face `ρ ⊆ τ`, each `ζ τ i`
  coincides with one `ζ ρ k`. On `O ρ` this follows from `restrict`; `O ρ` is
  preconnected and the sets where `ζ τ i = ζ ρ k` are closed and, on `O ρ`, pairwise
  disjoint, so one index works on all of `O ρ`, and then on its closure by continuity.
- `exists_restrictMap`: the resulting index map `κ` is monotone and onto, hence
  (`steps_of_monotone_surjective`) starts at `0`, moves by steps `0` or `1` and ends at the
  last index; moreover `l τ = 0` exactly when `l ρ = 0`.

## The interpolation

For a finite vertex set `τ` and a point `x`, `avgZ τ i x = ∑ v, x v * ζ τ i (e_v)` is the
average of the vertex values of the `i`-th section, weighted by the barycentric
coordinates of `x`.

- `avgZ_strictMono`: on `O τ` these averages are strictly increasing in `i`; this is
  where `sep` is used.
- `Z_eq_of_avgZ_eq`: on the closure of `O τ`, two consecutive sections with equal
  averages at `x` agree at `x`.
- `interpOver τ x s` interpolates (module `SectionLift.Interpolation`) affinely in `s`
  between the values `ζ τ i x` placed at the nodes `avgZ τ i x`, and
  `sectionInterp (x, s)` is `interpOver ρ x s` for the face `ρ` whose open simplex
  contains `x` (`sectionInterp_eq`).
- `interpOver_eq`: on the closure of `O τ`, the interpolation over `τ` agrees with the
  one over the face of the point, by `exists_restrictMap` and `interp_reindex`.
- `continuous_sectionInterp`: `sectionInterp` is continuous on `|L| × ℝ`. Each
  `interpOver τ` is continuous on the closed set `closure (O τ) × ℝ`
  (`continuousOn_interp` with `Z_eq_of_avgZ_eq`), and these finitely many closed sets
  cover `|L| × ℝ`.

## Provenance

The hypotheses are those of the target statement, which follows the proof of Theorem 3.12
in M. Coste, *An introduction to semialgebraic geometry* (literature ID
`coste-2002-introduction-semialgebraic-geometry`), printed pp. 52–54. For `x ∈ O ρ` the
nodes `avgZ ρ i x` are strictly increasing, so on each vertical segment
`{x} × [avgZ ρ i x, avgZ ρ (i + 1) x]` between consecutive lifted graph simplices,
`sectionInterp` is the affine map onto `[ζ ρ i x, ζ ρ (i + 1) x]`. This is Coste's map on
vertical segments (printed p. 53), with the base triangulation `g` of the source replaced
by the identity of `|L|`. Coste defines his map over each simplex of `L` and glues along
faces. Here `sectionInterp` is a single function on all of `|L| × ℝ`, constant below the
first and above the last node, and its continuity is proved on the closed cover by the sets
`closure (O τ) × ℝ` using `interpOver_eq`.
