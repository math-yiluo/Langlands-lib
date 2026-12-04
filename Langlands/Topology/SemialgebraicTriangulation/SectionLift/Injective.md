# Injectivity of the map from the lifted complex

The module `Langlands.Topology.SemialgebraicTriangulation.SectionLift.Injective` proves
`SectionData.liftMap_injective`: the map `D.liftMap` from the realization of the lifted
complex `D.liftComplex` (module `SectionLift.Complex`) to `|L| × ℝ` is injective.

## Proof

Let `μ`, `μ'` have the same image. Then they have the same projection `x`, lying in the
open simplex `O ρ`. Both mean heights lie in `[avgZ ρ 0 x, avgZ ρ (l ρ - 1) x]`
(`meanHt_mem_Icc`), where the interpolation `Ψ(x, ·)` is strictly increasing
(`interp_strictMonoOn`, using `avgZ_strictMono` and the strict monotonicity of the
sections on `O ρ`); hence the mean heights are equal. By `exists_gen_of_mem` the supports
lie in staircase sets `gen ρ j k c` and `gen ρ j' k' c'` over `ρ`, with `k ∈ {j, j + 1}`
and `k' ∈ {j', j' + 1}`. It remains to show `eq_of_staircase`: two such points with
equal projections and equal mean heights are equal.

Write `colMean μ v = ∑ r, μ ⟨v, r⟩ * ht ⟨v, r⟩` for the mean height over the vertex `v`;
the mean height is `∑ v, colMean μ v` (`sum_colMean`).

- `colMean_cmp`: the mean heights over the individual vertices are comparable, i.e.
  `colMean μ v ≤ colMean μ' v` for all `v`, or the reverse for all `v`. If the upper
  section of one staircase lies below the lower section of the other, this holds vertex by
  vertex (`colMean_le_of_le`). Otherwise both staircases lie between the same two sections,
  and the comparison follows from the order of the cuts (`colMean_le_of_cut_lt`), or, for
  equal cuts, from the agreement over all vertices except the cut vertex
  (`colMean_eq_of_ne_cut`).
- Since the sums over `v` are equal, comparability forces `colMean μ v = colMean μ' v`
  for every `v`.
- Over a fixed vertex `v ∈ ρ`, the coordinates of `μ` sit at the heights of two
  consecutive sections over `ρ`, and no height over `v` lies strictly between them
  (`ht_le_or_le`); the same holds for `μ'`. `eq_of_moments` then shows that the
  coordinates over `v` agree. With `Q(h) = (h - a)(h - b)` and `Q'(h) = (h - a')(h - b')`,
  both nonnegative on all heights (`sq_nonneg_heights`), the weights `f` carried by
  `{a, b}` satisfy `∑ f Q = 0 ≤ ∑ f' Q`, and the weights `f'` carried by `{a', b'}`
  satisfy `∑ f' Q' = 0 ≤ ∑ f Q'`. Expanding the quadratics and using the equal zeroth
  and first moments, the second moments of `f` and `f'` are equal, so `∑ f' Q = 0` and
  `f'` is also carried by `{a, b}`. Then `f - f'` is carried by at most two distinct
  heights and has vanishing zeroth and first moments, so it is zero. Over vertices
  outside `ρ` both points vanish (`eq_zero_of_notMem`).

## Provenance

In the proof of Theorem 3.12 of M. Coste, *An introduction to semialgebraic geometry*
(literature ID `coste-2002-introduction-semialgebraic-geometry`), printed pp. 52–54, the
injectivity of the triangulating map is part of the geometric construction and is not
spelled out. The argument here is written for the map `liftMap` of this proof.
