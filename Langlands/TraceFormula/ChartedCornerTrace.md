# Fixed lines and character traces in a common local chart

Let `e : G ≃ₜ* H` identify two locally profinite groups, carry the Haar measure
`μ` to `ν`, and send a compact open subgroup `K` to `L`.

- `finrank_fixedVectors_le_one_of_chart` bounds the dimension of the `K`-fixed
  space of an irreducible admissible representation by one when the target
  corner is commutative. Pullback of corners (`cornerCoordinateEquiv`) is
  bijective, so it transfers commutativity (`corner_mul_comm_of_chart`).
  For a nonzero fixed space the bound follows from
  `finrank_fixedVectors_eq_one_of_corner_comm`.
- `distribution_pullback_chart` applies `BaseChange.distribution_comp_equiv`
  to the inverse chart. The pushforward of `ν` under `e⁻¹` is `μ`.
- `distribution_cornerTest_comp_symm` evaluates a target corner test for
  `ρ ∘ e⁻¹` by pulling back the test to `G` with `cornerCoordinateEquiv`. When the
  `K`-fixed space is a line, the trace of the pulled-back corner action is its
  scalar.
