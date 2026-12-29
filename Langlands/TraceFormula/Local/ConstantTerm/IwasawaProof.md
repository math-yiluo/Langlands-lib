# Proof of the existence, uniqueness and scaling of the measure on `U × K`

This module proves `Langlands.TraceFormula.Local.ConstantTerm.IwasawaMeasureStatement`, stated in
`Langlands.TraceFormula.Local.ConstantTerm.Iwasawa`, as the theorem
`Langlands.TraceFormula.Local.ConstantTerm.iwasawaMeasure`. Fix an `IwasawaChart G M` `C`, a left
Haar measure `dg` on `G` and a left Haar measure `dm` on `M`.

## The parabolic subgroup

`C.P` is the subgroup `i(M) U` of `G`, with carrier the range of `leviMap (m, u) = i(m) u`. It is
closed under products because `i(m) u · i(m') u' = i(m m') · (i(m')⁻¹ u i(m')) u'`, and under
inverses because `(i(m) u)⁻¹ = i(m⁻¹) · (i(m) u⁻¹ i(m)⁻¹)`; both conjugates lie in `U` by the field
`normal` (`conj_inv_mem` is the case of `i(m)⁻¹`). `isClosed_P`: `P` is closed, as the range of
the closed embedding `levi`. `leviHomeomorph : M × U ≃ₜ P` is the corestriction of that closed
embedding, and `factor_P` restates `G = i(M) U K` as `G = P K`.

The instances `secondCountableTopologyU`, `secondCountableTopologyK`, `secondCountableTopologyP`,
`borelSpaceU`, `borelSpaceK`, `borelSpaceP` and `locallyCompactSpaceP` transfer these properties
from `G` to the subgroups.

## A left Haar measure on `P`

`isMulLeftInvariant_levi`: for left Haar measures `dm` on `M` and `du` on `U`, the image of
`dm × du` under `leviHomeomorph` is left invariant. Writing `p₀ = i(m₀) u₀`,
`leviHomeomorph_mul` gives `p₀ · i(m) u = i(m₀ m) · (conjU u₀ m) u` with
`conjU u₀ m = i(m)⁻¹ u₀ i(m)`. So left translation by `p₀` corresponds to the skew product
`(m, u) ↦ (m₀ m, conjU u₀ m · u)`, which preserves `dm × du` by
`MeasureTheory.MeasurePreserving.skew_product`: the first coordinate is a left translation in `M`,
and for each `m` the second is a left translation in `U`.

`isHaarMeasure_levi`: that image is a Haar measure. It is finite on compact sets and positive on
nonempty open sets because `leviHomeomorph` is a homeomorphism and `dm × du` has both properties.

## Existence

`exists_productHaar` takes `du` and `dk` to be the Haar measures `haar` on `U` and `K`. The
theorem `Langlands.CompactFactorization.exists_pos_eq_smul_map_mul_prod`, applied to the closed
subgroup `P`, the compact subgroup `K` and the left Haar measure of `isHaarMeasure_levi`, gives
`c > 0` with `dg = c · (dp × dk).map ((p, k) ↦ p k)`. The rewriting
`(dp × dk) = ((dm × du) × dk).map (leviHomeomorph × id)` (`map_prod_map`), the associativity
`prodAssoc_prod`, and `Measure.map_map` turn the composite into `iwasawaMap`; moving `c` inside
with `prod_smul_left`, `Measure.prod_smul_right` and `Measure.map_smul` gives
`dg = (dm × ((c • du) × dk)).map iwasawaMap`. Since `c ≠ 0`, `c • du` is again a Haar measure
(`IsHaarMeasure.nnreal_smul`).

## Uniqueness

`eq_of_isIwasawaMeasure`: let `du₁ × dk₁` and `du₂ × dk₂` both satisfy the formula. By uniqueness
of Haar measure (`isMulLeftInvariant_eq_smul`), `du₁ = a • du₂` and `dk₁ = b • dk₂` for some
`a b : ℝ≥0`, so `du₁ × dk₁ = (a b) • (du₂ × dk₂)` and the two formulas give `dg = (a b) • dg`.
Evaluating on a compact neighbourhood `S` of `1`, where `0 < dg S < ∞`, forces `a b = 1`.

## The chosen measure and scaling

`radicalMeasure_spec`: since a product of Haar measures satisfying the formula exists,
`radicalMeasure dg dm` is one of them (the `dite` in its definition takes the positive branch).

`radicalMeasure_smul`: write `radicalMeasure dg dm = du × dk`. Then `((a / b) • du) × dk` is a
product of Haar measures, and
`((b • dm) × ((a / b) • (du × dk))).map iwasawaMap = (b · (a / b)) • dg = a • dg`. By uniqueness
for the Haar measures `a • dg` and `b • dm`, it equals `radicalMeasure (a • dg) (b • dm)`.

`iwasawaMeasure` assembles `radicalMeasure_spec`, `eq_of_isIwasawaMeasure` and
`radicalMeasure_smul`.
