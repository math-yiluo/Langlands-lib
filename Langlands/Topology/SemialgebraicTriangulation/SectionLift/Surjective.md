# The image of the map from the lifted complex

The module `Langlands.Topology.SemialgebraicTriangulation.SectionLift.Surjective` proves
`SectionData.exists_liftMap_eq`: if `x ∈ O ρ` with `l ρ > 0`, and `t` lies between
`ζ ρ 0 x` and `ζ ρ (l ρ - 1) x`, then `(x, t)` is the image under `D.liftMap` of a point
of the realization of the lifted complex `D.liftComplex` (module `SectionLift.Complex`).

## Proof

Since `Ψ(x, ·)` interpolates between the values `ζ ρ i x` at the strictly increasing
nodes `avgZ ρ i x`, there is `s ∈ [avgZ ρ 0 x, avgZ ρ (l ρ - 1) x]` with `Ψ(x, s) = t`
(`exists_interp_eq`). It then suffices to find a point `μ` with projection `x` and mean
height `s`; this is `exists_meanHt_eq`.

For `exists_meanHt_eq`, let `j` be the largest index with `avgZ ρ j x ≤ s` and
`k = min (j + 1) (l ρ - 1)`, so `avgZ ρ j x ≤ s ≤ avgZ ρ k x` and `k ∈ {j, j + 1}`. The
path `pathVec x ρ j k u`, `u ∈ [0, 1]`, starts with the coordinate `x v` placed on the
lifted vertex over `v` at the height of the `j`-th section over `ρ` and moves it to the
lifted vertex at the height of the `k`-th section, one vertex at a time, starting with the
largest vertex, at unit speed (`moved`). Along the path:

- the projection stays `x` (`projVec_pathVec`);
- the support stays in a staircase set `gen ρ j k c` (`positiveCoordinates_pathVec_subset`),
  so the path stays in the realization of the lifted complex. Here the cut `c` is the
  natural-number supremum `(ρ.filter fun v => moved x u v < x v).sup Fin.val` of the
  indices of the vertices of `ρ` not yet completely moved, which is `0` when there is no
  such vertex (for instance at `u = 1`). A lifted vertex over `v` in the support either
  lies at the height of the `j`-th section with `moved x u v < x v`, and then `v ≤ c`; or
  it lies at the height of the `k`-th section with `moved x u v > 0`. In the second case
  every vertex above `v` has moved completely (`moved_eq_of_pos`), so every unfinished
  index is at most `v` and `c ≤ v`; this includes the empty case, where `c = 0`;
- the mean height `∑ v, ((x v - moved v) * ζ ρ j (e_v) + moved v * ζ ρ k (e_v))`
  (`meanHt_pathVec`) is continuous in `u` and runs from `avgZ ρ j x` at `u = 0` to
  `avgZ ρ k x` at `u = 1`.

The intermediate value theorem gives a time `u` with mean height `s`.

## Provenance

In the proof of Theorem 3.12 of M. Coste, *An introduction to semialgebraic geometry*
(literature ID `coste-2002-introduction-semialgebraic-geometry`), printed pp. 52–54,
the triangulating map is onto each graph and band by construction. The path argument here
is written for the map `liftMap` of this proof.
