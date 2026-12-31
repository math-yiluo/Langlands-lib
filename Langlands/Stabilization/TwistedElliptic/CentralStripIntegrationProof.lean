import Langlands.Stabilization.TwistedElliptic.CentralStripIntegration
import Langlands.Stabilization.TwistedElliptic.CentralFibreIntegral
import Langlands.Stabilization.TwistedElliptic.CentralPeriodization

/-! # The strip integration criterion -/

open MeasureTheory Set
open scoped ENNReal

namespace Langlands.Stabilization.TwistedElliptic

open CentralSequence

theorem centralStripIntegration : CentralStripIntegrationStatement := by
  intro K B H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j p _ Δ Γ Λ _ _ _ κ μ ν
    _ _ _ _ _ _ _ _ _ hj hjm hp hex hc hrat hle U E hU hE S T Y R W c hS hT hR hs hW
    hY hw hr hstrip h0 hf he
  refine integral_of_fibre_test j p κ μ ν hjm hp hex hs h0 hf ?_
  intro a ha hoff hon
  let w := fun h => c * W.indicator (1 : H → ℝ≥0∞) h
  have hw' (l : Λ) (h : H) : w (l * h) = w h := by
    unfold w
    by_cases hh : h ∈ W
    · rw [indicator_of_mem ((hw l h).mpr hh), indicator_of_mem hh]; rfl
    · rw [indicator_of_notMem (mt (hw l h).mp hh), indicator_of_notMem hh]
  have him (h) (hh : h ∈ p.range) : (∑' m : Γ.map p, a (m * h)) = w h := by
    obtain ⟨b, rfl⟩ := hh
    exact (periodize_image j p Δ Γ κ hj hjm hrat hc hS hT hs hY a hon b).trans (hstrip b)
  have hm : Γ.map p ≤ Λ ⊓ p.range := by
    refine le_inf hle ?_
    rintro _ ⟨b, _, rfl⟩
    exact ⟨b, rfl⟩
  have hu : (U.index : ℝ≥0∞) ≠ 0 := by exact_mod_cast hU
  apply (ENNReal.mul_right_inj hu (ENNReal.natCast_ne_top _)).mp
  rw [he]
  apply integral_periodize Λ U hU ν hR hW hr a ha (E * c)
  intro h
  rw [periodize_target Λ p.range (Γ.map p) hm hE a w hoff hw' him]
  simp only [E, U, w, mul_assoc]

end Langlands.Stabilization.TwistedElliptic
