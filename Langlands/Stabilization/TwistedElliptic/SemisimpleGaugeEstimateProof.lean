import Langlands.Stabilization.TwistedElliptic.SemisimpleGaugeGoodReductionProof
import Langlands.GroupScheme.Rational.SemisimpleOrderEstimateProof
import Langlands.Stabilization.TwistedElliptic.TamagawaTraceTests

/-! # Second-order estimate for a semisimple rational gauge -/

open Filter

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

/-- The uniform order estimate applies to the normalized slice mass at almost
every finite place of a semisimple group. -/
theorem semisimpleGaugeEstimate : SemisimpleGaugeEstimateStatement.{u} := by
  intro F _ _ A d a hA
  obtain ⟨C, hC, hbound⟩ := semisimpleOrderEstimate.{u} d
  refine ⟨C, hC, ?_⟩
  filter_upwards [semisimpleGaugeGoodReduction a hA] with v hv
  obtain ⟨k, _, _, G, _, hG, hd, hq, he⟩ := hv
  rw [he, ← hq, Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv]
  exact hbound k G hG hd

end Langlands.Stabilization.TwistedElliptic
