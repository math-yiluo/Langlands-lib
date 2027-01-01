import Langlands.TraceFormula.Local.ArthurChartLimitStatement
import Langlands.Endoscopy.Weighted.LogChartsProof

/-! # Quantitative convergence of the Arthur sum from a logarithmic expansion -/

noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Langlands.TraceFormula.Local

open Endoscopy.Weighted.Unramified

universe u w

/-- The Arthur sum converges to the specialized chart expansion off the root walls.
For a fixed radius and degree bound the error exponent is uniform in the expansion. -/
theorem arthurChartLimit : ArthurChartLimitStatement.{u,w} := by
  intro F _ _ _ _ _ _ _ _ T _ d hd D
  obtain ⟨e, he, hbound⟩ := chartFunctions_estimate logCharts.{0,0,u}.2.1 F d hd.1 hd.2 D
  refine ⟨e, he, ?_⟩
  intro G M _ _ _ _ _ θ τ E _ _ _ _ _ R a X p J Q C dg _ m ω f l hl g hg hsum
  obtain ⟨B, hB⟩ := hbound g hg
  have hp : Tendsto (fun t => d t ^ e) (𝓝 1) (𝓝 0) := by
    simpa [Real.zero_rpow he.ne'] using hd.2.rpow_const (Or.inr he.le)
  have hlim : Tendsto g (𝓝 1) (𝓝 (g 1)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) hB ?_
    simpa using hp.const_mul B
  have hwithin : l ≤ 𝓝 1 := nhdsWithin_le_nhds
  have hs := (hlim.mono_left hwithin).congr' hsum.symm
  refine ⟨hs, hs.limUnder_eq, max B 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  filter_upwards [hsum, hB.filter_mono hwithin] with t ht hb
  rw [ht]
  exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (hd.1 t) e))

end Langlands.TraceFormula.Local
