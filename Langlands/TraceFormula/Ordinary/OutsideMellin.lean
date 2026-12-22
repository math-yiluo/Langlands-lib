import Langlands.TraceFormula.Ordinary.OutsideGamma
import Langlands.Global.Hecke.ConeMellin

/-! # Finite order of Mellin transforms with a Gaussian moment in the logarithm -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set Module
open Langlands.Global.Hecke

namespace Langlands.TraceFormula.Ordinary.OutsideRatios

section Moment
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X} {N : X → ℝ} {f : X → ℂ}

/-- An absolute moment sufficient for a quadratic bound on the Mellin transform. -/
def GaussianMoment (μ : Measure X) (S : Set X) (N : X → ℝ) (f : X → ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ IntegrableOn (fun x => ‖f x‖ * Real.exp (c * Real.log (N x) ^ 2)) S μ

private theorem rpow_bound {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (σ : ℝ) :
    r ^ σ ≤ Real.exp (c * Real.log r ^ 2) * Real.exp (σ ^ 2 / c) := by
  rw [Real.rpow_def_of_pos hr, ← Real.exp_add, Real.exp_le_exp, ← sub_le_iff_le_add',
    le_div_iff₀ hc]
  nlinarith [sq_nonneg (c * Real.log r - σ), sq_nonneg (c * Real.log r), sq_nonneg σ]

theorem GaussianMoment.mellin (hf : GaussianMoment μ S N f) (hS : MeasurableSet S)
    (hN : Measurable N) (hp : ∀ x ∈ S, 0 < N x) (hm : AEStronglyMeasurable f (μ.restrict S)) :
    EntireOfFiniteOrder (fun z : ℂ => ∫ x in S, f x * (N x : ℂ) ^ z ∂μ) := by
  obtain ⟨c, hc, hi⟩ := hf
  let g := fun x => ‖f x‖ * Real.exp (c * Real.log (N x) ^ 2)
  let B := ∫ x in S, g x ∂μ
  have hB : 0 ≤ B := integral_nonneg fun x => by dsimp [g]; positivity
  have hbound (σ : ℝ) (x : X) (hx : x ∈ S) :
      ‖f x‖ * N x ^ σ ≤ g x * Real.exp (σ ^ 2 / c) := by
    dsimp only [g]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (rpow_bound hc (hp x hx) σ) (norm_nonneg _)
  have hint (σ : ℝ) : IntegrableOn (fun x => ‖f x‖ * N x ^ σ) S μ := by
    refine Integrable.mono' (hi.mul_const (Real.exp (σ ^ 2 / c)))
      (hm.norm.mul (hN.pow_const σ).aestronglyMeasurable) ?_
    refine (ae_restrict_mem hS).mono fun x hx => ?_
    rw [norm_mul, norm_norm, Real.norm_of_nonneg (Real.rpow_nonneg (hp x hx).le _)]
    exact hbound σ x hx
  have hd := differentiable_setIntegral_mul_cpow μ hS hN hp hm hint
  refine ⟨fun z _ => hd.analyticAt z, B + c⁻¹, 2, by positivity, fun z => ?_⟩
  have h : ‖∫ x in S, f x * (N x : ℂ) ^ z ∂μ‖ ≤ B * Real.exp (z.re ^ 2 / c) := by
    unfold B
    rw [← integral_mul_const]
    refine norm_integral_le_of_norm_le (hi.mul_const _) ((ae_restrict_mem hS).mono fun x hx => ?_)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hp x hx) z]
    exact hbound z.re x hx
  have hz : z.re ^ 2 ≤ (1 + ‖z‖) ^ 2 := by
    rw [← sq_abs z.re]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm z).trans
      (le_add_of_nonneg_left zero_le_one)) _
  rw [add_mul, Real.exp_add]
  refine h.trans (mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (Real.exp_pos _).le)
  · refine le_trans ?_ (Real.add_one_le_exp _)
    exact (le_mul_of_one_le_right hB (one_le_pow₀ (by simp))).trans (le_add_of_nonneg_right zero_le_one)
  · rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hz (by positivity)

theorem GaussianMoment.of_bounded_log (hS : MeasurableSet S) (hN : Measurable N)
    (hf : IntegrableOn f S μ) {C : ℝ} (hC : ∀ x ∈ S, |Real.log (N x)| ≤ C) :
    GaussianMoment μ S N f := by
  refine ⟨1, one_pos, Integrable.mono' (hf.norm.mul_const (Real.exp (C ^ 2)))
    (hf.norm.aestronglyMeasurable.mul (show Measurable
      (fun x => Real.exp (1 * Real.log (N x) ^ 2)) by fun_prop).aestronglyMeasurable) ?_⟩
  refine (ae_restrict_mem hS).mono fun x hx => ?_
  rw [norm_mul, norm_norm, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.exp_le_exp, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC x hx) _

end Moment

section Cone
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  {D : DyadicCone E} {μ : Measure E} (T : D.ThetaData μ)

theorem EntireOfFiniteOrder.shell :
    EntireOfFiniteOrder T.J := by
  have hb (x : E) (hx : x ∈ D.piece 0) :
      |Real.log (D.N x)| ≤ (finrank ℝ E : ℝ) * Real.log 2 := by
    obtain ⟨hl, hu⟩ := D.bounds_of_mem_piece_zero hx
    exact abs_le.mpr ⟨hl.le, hu.trans D.finrank_mul_log_two_pos.le⟩
  have hg := GaussianMoment.of_bounded_log (D.measurableSet_piece 0) D.measurable_N T.integrableOn_χ hb
  simpa only [← sub_eq_add_neg] using!
    (hg.mellin (D.measurableSet_piece 0) D.measurable_N (fun x hx => D.pos x hx.1)
      T.integrableOn_χ.aestronglyMeasurable).translate (-1)

theorem EntireOfFiniteOrder.upper
    (hg : GaussianMoment μ D.upper D.N (fun x => T.f x * T.χ x)) : EntireOfFiniteOrder T.E1 := by
  simpa only [← sub_eq_add_neg] using!
    (hg.mellin D.measurableSet_upper D.measurable_N (fun x hx => D.pos x hx.1)
      T.aestronglyMeasurable_f).translate (-1)

theorem EntireOfFiniteOrder.lower
    (hg : GaussianMoment μ D.lower D.N (fun x => T.g x * T.χ x)) : EntireOfFiniteOrder T.E2 := by
  simpa only [← sub_eq_add_neg] using!
    (hg.mellin D.measurableSet_lower D.measurable_N (fun x hx => D.pos x hx.1)
      T.aestronglyMeasurable_g).translate (-2)

end Cone
end Langlands.TraceFormula.Ordinary.OutsideRatios
