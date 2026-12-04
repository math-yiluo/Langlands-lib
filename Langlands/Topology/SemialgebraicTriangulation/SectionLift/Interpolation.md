# Piecewise affine interpolation through finitely many nodes

The module `Langlands.Topology.SemialgebraicTriangulation.SectionLift.Interpolation`
provides the one-variable interpolation that sends the vertical segments between lifted
graph simplices affinely onto the segments between consecutive sections, in the proof of
`Langlands.Topology.SemialgebraicTriangulation.SectionLiftTriangulationStatement`.

## Definitions

- `clampUnit u = max 0 (min 1 u)` clamps a real number to `[0, 1]`.
- `interpPiece a₀ a₁ b₀ b₁ s = (b₁ - b₀) * clampUnit ((s - a₀) / (a₁ - a₀))`. For
  `a₀ < a₁` it is the ramp rising from `0` to `b₁ - b₀` as `s` runs from `a₀` to `a₁`,
  constant outside. For `a₀ = a₁` it is identically `0`, because division by `0` gives
  `0` in Lean.
- `interp n a b s = b 0 + ∑ i < n - 1, interpPiece (a i) (a (i + 1)) (b i) (b (i + 1)) s`.
  It is defined for all data. When the nodes are nondecreasing and coinciding consecutive
  nodes carry equal values, it is the piecewise affine function through the points
  `(a i, b i)`, `i < n`: affine between consecutive distinct nodes and constant outside
  `[a 0, a (n - 1)]`.

These two conditions are sufficient for the interpolation to pass through all the
prescribed values (`interp_node`). Monotonicity of the nodes is not necessary: for
`n = 2`, nodes `a 0 = 1`, `a 1 = 0` and values `b 0 = 0`, `b 1 = 1`, the defining clamp
gives `interp 2 a b 1 = 0` and `interp 2 a b 0 = 1`. Coinciding consecutive nodes with
different values, however, are never interpolated, since the interpolation takes a single
value at their common node (and the ramp between them is `0`). At such a collision the
interpolation is in general not continuous in its nodes either. For example, take `n = 2`, nodes `0, ε`, values `0, 1` and `s = 1`: the
interpolation equals `1` for `0 < ε ≤ 1` and `0` for `ε = 0`. Continuity in the data holds
at every point where each pair of consecutive nodes is either distinct or carries equal
values; see `continuousWithinAt_interpPiece` and `continuousOn_interp` below.

## Results

- `continuous_interp`: `interp n a b` is continuous in `s`.
- `interp_node`, `interp_node_of_strictMono`: `interp n a b (a i) = b i` when the
  nodes are monotone and coinciding consecutive nodes carry coinciding values, in
  particular when the nodes are strictly increasing.
- `interp_strictMonoOn`: for strictly increasing nodes and values the interpolation is
  strictly increasing on `[a 0, a (n - 1)]`.
- `sign_interp_sub`: for such nodes and values and `s ∈ [a 0, a (n - 1)]`, the sign of
  `interp n a b s - b i` is the sign of `s - a i`.
- `exists_interp_eq`: for `n > 0` and strictly increasing nodes, every value in
  `[b 0, b (n - 1)]` is attained at some `s ∈ [a 0, a (n - 1)]` (intermediate value
  theorem).
- `continuousWithinAt_interpPiece`: a ramp whose nodes, values and argument depend
  continuously (within a set `U`) on a parameter is continuous in the parameter at every
  point `p` where `A₀ p = A₁ p → B₀ p = B₁ p`, that is, where its nodes differ or its
  values agree. At a point with equal nodes and equal values the ramp is `0` and is
  bounded by `|B₁ - B₀|`, which tends to `0`.
- `continuousOn_interp`: if nodes `a i` and values `b i` depend continuously on a
  parameter on a set `T`, and for every `x ∈ T` and `i + 1 < n`,
  `a i x = a (i + 1) x → b i x = b (i + 1) x`, then
  `(x, s) ↦ interp n (a · x) (b · x) s` is continuous on `T × ℝ`. It applies
  `continuousWithinAt_interpPiece` to each ramp.
- `sum_reindex_steps`, `interp_reindex`: if the nodes and values `a' i = a (κ i)`,
  `b' i = b (κ i)` (`i < n'`) are obtained from `a`, `b` by an index map `κ` with
  `κ 0 = 0`, steps `0` or `1`, and `κ (n' - 1) = n - 1`, and `b' 0 = b 0`, the two
  interpolations are equal. This lets the interpolation over a face be compared
  with the interpolation over one of its faces.

## Provenance

These are elementary facts about piecewise affine functions of one variable, written for
this proof; they are not taken from a source.
