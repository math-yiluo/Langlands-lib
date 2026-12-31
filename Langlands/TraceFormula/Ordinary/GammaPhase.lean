import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Growth of the gamma phase in a strip about the real axis -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Complex MeasureTheory Set Filter Metric
open scoped Topology ComplexConjugate

namespace Langlands.TraceFormula.Ordinary

/-- Quotient of conjugate gamma factors along the real axis. -/
def gammaPhase (a : ℝ) (z : ℂ) : ℂ := Gamma (a + z * I) / Gamma (a - z * I)

namespace gammaPhase

theorem norm_beta (u v : ℂ) :
    ‖betaIntegral u v‖ ≤ ‖betaIntegral u.re v.re‖ := by
  unfold betaIntegral
  simp only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (le_abs_self _).trans_eq ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← integral_complex_ofReal]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have h₁ : 0 < 1 - x := sub_pos.mpr hx.2
  rw [norm_mul, ← ofReal_one, ← ofReal_sub, norm_cpow_eq_rpow_re_of_pos hx.1,
    norm_cpow_eq_rpow_re_of_pos h₁, ofReal_mul, ofReal_cpow hx.1.le, ofReal_cpow h₁.le]
  simp

/-- Move right at fixed imaginary part. The relative loss is bounded by
the quotient of real gamma values. -/
theorem vertical {s t : ℂ} (hs : 0 < s.re) (ht : s.re < t.re) (hi : s.im = t.im) :
    ‖Gamma s‖ / ‖Gamma t‖ ≤ ‖Gamma (s.re : ℂ)‖ / ‖Gamma (t.re : ℂ)‖ := by
  let u := t - s
  have hu : 0 < u.re := by simpa [u] using ht
  have he : (u.re : ℂ) = u := by apply Complex.ext <;> simp [u, hi]
  have hsum : (s.re : ℂ) + (u.re : ℂ) = (t.re : ℂ) := by
    rw [← ofReal_add]
    simp [u]
  have h := norm_beta s u
  rw [betaIntegral_eq_Gamma_mul_div _ _ hs hu,
    betaIntegral_eq_Gamma_mul_div _ _ (by simpa using hs) (by simpa using hu),
    hsum, he, show s + u = t by simp [u], norm_div, norm_div, norm_mul, norm_mul,
    mul_div_right_comm, mul_div_right_comm (‖Gamma (s.re : ℂ)‖)] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos hu))

variable {a : ℝ}

theorem norm_real (ha : 0 < a) (x : ℝ) : ‖gammaPhase a x‖ = 1 := by
  have h : (a : ℂ) - x * I = conj ((a : ℂ) + x * I) := by simp [sub_eq_add_neg]
  have hn : Gamma ((a : ℂ) + x * I) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using ha)
  rw [gammaPhase, h, Gamma_conj, norm_div, norm_conj, div_self (norm_ne_zero_iff.mpr hn)]

theorem analytic_gamma {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ Gamma z := by
  have ho : IsOpen {u : ℂ | 0 < u.re} := isOpen_lt continuous_const continuous_re
  suffices DifferentiableOn ℂ Gamma {u : ℂ | 0 < u.re} from
    this.analyticOnNhd ho z hz
  intro w hw
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_Gamma
  intro n hn
  subst w
  simp at hw
  exact (Nat.cast_nonneg n).not_gt hw

theorem analytic {z : ℂ} (h : |z.im| < a) : AnalyticAt ℂ (gammaPhase a) z := by
  have hp : 0 < ((a : ℂ) + z * I).re := by simpa using (abs_lt.mp h).2
  have hm : 0 < ((a : ℂ) - z * I).re := by
    simp only [sub_re, ofReal_re, mul_I_re]
    linarith [(abs_lt.mp h).1]
  have h₁ : AnalyticAt ℂ (fun w => (a : ℂ) + w * I) z :=
    analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have h₂ : AnalyticAt ℂ (fun w => (a : ℂ) - w * I) z :=
    analyticAt_const.sub (analyticAt_id.mul analyticAt_const)
  exact ((analytic_gamma hp).comp_of_eq h₁ rfl).div ((analytic_gamma hm).comp_of_eq h₂ rfl)
    (Gamma_ne_zero_of_re_pos hm)

theorem estimate {z : ℂ} (h : |z.im| < a) (h' : |z.im| < 1 / 2) :
    ‖gammaPhase a z‖ ≤
      ‖Gamma ((a - z.im : ℝ) : ℂ)‖ / ‖Gamma ((a + z.im + 1 : ℝ) : ℂ)‖ *
        ‖(a : ℂ) - z * I‖ := by
  let s := (a : ℂ) + z * I
  let t := conj ((a : ℂ) - z * I)
  have hs : s.re = a - z.im := by simp [s, sub_eq_add_neg]
  have ht : t.re = a + z.im := by simp [t]
  have hp : 0 < s.re := by rw [hs]; exact sub_pos.mpr (abs_lt.mp h).2
  have hm : 0 < t.re := by rw [ht]; linarith [(abs_lt.mp h).1]
  have hn : t ≠ 0 := fun he => by rw [he, zero_re] at hm; exact lt_irrefl _ hm
  have hb := vertical (t := t + 1) hp
    (by rw [hs, add_re, one_re, ht]; linarith [(abs_lt.mp h').1]) (by simp [s, t])
  rw [Gamma_add_one t hn, norm_mul, mul_comm ‖t‖, ← div_div, div_le_iff₀ (norm_pos_iff.mpr hn),
    hs, add_re, ht, one_re] at hb
  simpa only [gammaPhase, s, t, norm_div, Gamma_conj, norm_conj] using hb

/-- Uniform linear growth in a strip of positive width about the real axis. -/
theorem strip (ha : 0 < a) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ z : ℂ, |z.im| ≤ δ →
      AnalyticAt ℂ (gammaPhase a) z ∧ ‖gammaPhase a z‖ ≤ C * (a + ‖z‖) := by
  let f (y : ℝ) := ‖Gamma ((a - y : ℝ) : ℂ)‖ / ‖Gamma ((a + y + 1 : ℝ) : ℂ)‖
  have hp : 0 < (((a - 0 : ℝ) : ℂ)).re := by simpa using ha
  have hm : 0 < (((a + 0 + 1 : ℝ) : ℂ)).re := by simp; linarith
  have hc : ContinuousAt f 0 := by
    have h₁ : ContinuousAt (fun y : ℝ => ((a - y : ℝ) : ℂ)) 0 := by fun_prop
    have h₂ : ContinuousAt (fun y : ℝ => ((a + y + 1 : ℝ) : ℂ)) 0 := by fun_prop
    exact ((analytic_gamma hp).continuousAt.comp_of_eq h₁ rfl).norm.div
      ((analytic_gamma hm).continuousAt.comp_of_eq h₂ rfl).norm
      (norm_ne_zero_iff.mpr (Gamma_ne_zero_of_re_pos hm))
  obtain ⟨δ, hδ, he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hc.eventually (gt_mem_nhds (show f 0 < f 0 + 1 by linarith)))
  refine ⟨min δ (min (a / 2) (1 / 4)), f 0 + 1, by positivity, ?_, fun z hz => ?_⟩
  · unfold f
    positivity
  have h : |z.im| < a := lt_of_le_of_lt (le_min_iff.mp (le_min_iff.mp hz).2).1 (by linarith)
  have h' : |z.im| < 1 / 2 := lt_of_le_of_lt (le_min_iff.mp (le_min_iff.mp hz).2).2 (by norm_num)
  refine ⟨analytic h, (estimate h h').trans ?_⟩
  have h₁ : f z.im < f 0 + 1 :=
    he (show z.im ∈ closedBall 0 δ by simpa [Real.norm_eq_abs] using (le_min_iff.mp hz).1)
  have h₂ : ‖(a : ℂ) - z * I‖ ≤ a + ‖z‖ := by
    simpa [Real.norm_of_nonneg ha.le] using norm_sub_le (a : ℂ) (z * I)
  exact mul_le_mul h₁.le h₂ (norm_nonneg _) (by unfold f; positivity)

end gammaPhase
end Langlands.TraceFormula.Ordinary
