# Quotient measures on finite products of groups

Module `Langlands.TraceFormula.PiQuotientMeasure`, namespace `Langlands.TraceFormula`.

## Setting

Let `G_i` (`i` in an index type `ι`) be topological groups, `C'_i ≤ G_i` subgroups, and
`C ≤ ∏_i G_i` a subgroup with `x ∈ C ↔ ∀ i, x_i ∈ C'_i` (hypothesis `hC`). For the measure
statements `ι` is finite, the `G_i` are Hausdorff, locally compact and second countable with
their Borel σ-algebras, and the `C'_i` are closed (hypothesis `hC'`).

## Contents

- `eq_pi_of_forall_mem_iff`: `C` is `Subgroup.pi univ C'`.
- `piLeftQuotientHomeomorph C' C hC : LeftQuotient C ≃ₜ ∀ i, LeftQuotient (C' i)`,
  `[x] ↦ ([x_i])_i` (`piLeftQuotientHomeomorph_mk`), the composite of the identification of
  `C` with `Subgroup.pi univ C'` and `leftQuotientPiHomeomorph` from
  `Langlands.Analysis.Local.LeftQuotientProduct`.
- `piSubgroupEquiv C' C hC : C ≃ₜ* ∀ i, C' i`, `x ↦ (x_i)_i`, with its coordinate lemmas.
- `isClosed_of_forall_mem_iff`: `C` is closed when every `C'_i` is.
- `exists_piSubgroupMeasure`: for right-invariant Haar measures `μC'_i` on the `C'_i`, there is
  a right-invariant Haar measure `M` on `C` whose image in `∏_i G_i` is
  `Measure.pi (i ↦ (μC'_i).map Subtype.val)`.
- `measurePreserving_piLeftQuotientHomeomorph`: let `μ_i` be Haar measures on the `G_i`,
  `μC'_i` right-invariant measures on the `C'_i`, finite on compact sets and positive on
  nonempty open sets, and `μC` such a measure on `C` with image `Measure.pi (i ↦ (μC'_i).map Subtype.val)`.
  If `ν'_i` is compatible with `(μ_i, μC'_i)` and `ν` with `(Measure.pi μ, μC)` (`IsCompatible`,
  the quotient integration formula of `Langlands.QuotientIntegration`), then
  `piLeftQuotientHomeomorph` is measure preserving from `ν` to `Measure.pi ν'`.
- `exists_compatible_piLeftQuotient`: given right-invariant Haar measures `μ_i` on the `G_i`
  and `μC'_i` on the `C'_i`, and quotient measures `ν'_i` compatible with `(μ_i, μC'_i)`, there
  exist a right-invariant Haar measure `μC` on `C` with image
  `Measure.pi (i ↦ (μC'_i).map Subtype.val)` and a quotient measure `ν` compatible with
  `(Measure.pi μ, μC)` that `piLeftQuotientHomeomorph` carries to `Measure.pi ν'`.

## Proofs

`exists_piSubgroupMeasure` transports `Measure.pi μC'` along `piSubgroupEquiv.symm`. The result
is a Haar measure since the map is a topological group isomorphism, and right invariant by
`isMulRightInvariant_of_continuousMulEquiv` (`Langlands.Analysis.Local.LeftQuotientProduct`).
Its image in `∏_i G_i` is computed by Mathlib's `Measure.map_map` and `Measure.pi_map_pi`.

`measurePreserving_piLeftQuotientHomeomorph` follows the identification of the quotient measure
in the proof of `piTwistedOrbitalIntegral` (module
`Langlands.TraceFormula.PiTwistedOrbitalIntegralProof`), with the twisted centralizer replaced
by a subgroup `C` given by the membership condition. The private lemmas `compactPiProduct`,
`measure_openPi_le_of_tensor_integrals_eq` and `eq_pi_of_tensor_integrals_eq` repeat the private
lemmas of the same names in that module: a regular measure on a finite product of Hausdorff,
locally compact, second countable spaces that has the same integrals of products of compactly
supported continuous real functions as a product of regular measures is that product. They
bound the measure of compact subsets of open rectangles with Mathlib's
`exists_continuous_one_zero_of_isCompact`, `Integrable.measure_le_integral` and
`integral_le_measure`, and conclude with `Measure.pi_eq_generateFrom` on the open sets.

To apply this to `ν` transported by the homeomorphism, each factor test `φ_i` on
`C'_i \ G_i` is lifted to a compactly supported continuous function `g_i` on `G_i` with
`∫_{C'_i} g_i(c x) dμC'_i(c) = φ_i([x])` (`exists_positiveLifting_of_isMulRightInvariant`,
`Langlands.Analysis.Local.QuotientCompatibleScaling`). The fiber average over `C` of
`x ↦ ∏_i g_i(x_i)` is `∏_i φ_i([x_i])`: the integral over `C` is an integral over its image in
`∏_i G_i`, which is the product of the images of the `μC'_i`, so finite Fubini
(`integral_fintype_prod_eq_prod`) splits it. The compatibility of `ν` and of each `ν'_i`
(`IsCompatible.integral_quotientAverageReal`) and finite Fubini on `∏_i G_i` then give equal
integrals of `∏_i φ_i` against `ν` transported and against `Measure.pi ν'`.

`exists_compatible_piLeftQuotient` takes `μC` from `exists_piSubgroupMeasure`, a compatible
`ν` from `compatibleMeasureExists` (the measures on the closed subgroup `C` and on the second
countable group `∏_i G_i` are regular), and applies
`measurePreserving_piLeftQuotientHomeomorph`.
