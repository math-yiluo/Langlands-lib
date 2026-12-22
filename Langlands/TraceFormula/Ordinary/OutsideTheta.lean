import Langlands.TraceFormula.Ordinary.OutsideMellin
import Langlands.Global.Hecke.ThetaDecay

/-! # Growth of the two tails of Hecke theta integrals -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Module NumberField NumberField.mixedEmbedding
open scoped Classical nonZeroDivisors
open Langlands.Global.Hecke

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.GaussianMoment

/-- A weight for which a Gaussian in the height or its inverse absorbs the growth. -/
def weight (c x : ℝ) : ℂ := Real.exp (c * Real.log x ^ 2)

private theorem weight_norm (c x : ℝ) : ‖weight c x‖ = Real.exp (c * Real.log x ^ 2) :=
  Complex.norm_of_nonneg (Real.exp_pos _).le

private theorem absorb {x n C c : ℝ} {z : ℂ} (hx : 1 ≤ x) (hn : 0 < n) (hC : 0 ≤ C)
    (hc : 0 < c) (hz : ‖z‖ ≤ C * Real.exp (-(c * (x ^ n⁻¹) ^ 2))) :
    ‖weight (c / 2 / n ^ 2) x * z‖ ≤ C * Real.exp (-(c / 2 * (x ^ n⁻¹) ^ 2)) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have h : Real.log x / n ≤ x ^ n⁻¹ := by
    have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 n⁻¹)
    rw [Real.log_rpow hx0] at hl
    rw [div_eq_inv_mul]
    linarith
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (div_nonneg (Real.log_nonneg hx) hn.le) h 2) (half_pos hc).le
  rw [div_pow, ← mul_div_assoc] at he
  rw [norm_mul, weight_norm]
  refine (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
  rw [div_mul_eq_mul_div]
  linarith

variable {K : Type*} [Field K] [NumberField K]
local notation "V" => mixedSpace K
local notation "D" => fundamentalDyadicCone (K := K)

private theorem measurable_weight (c : ℝ) : Measurable (fun x : V => weight c ((D).N x)) := by
  have := (D).measurable_N
  unfold weight
  fun_prop

private theorem of_weight {S : Set V} {f χ : V → ℂ} {c : ℝ} (hc : 0 < c)
    (hi : IntegrableOn (fun x => ‖weight c ((D).N x) * f x * χ x‖ * (D).N x ^ (0 : ℝ)) S volume) :
    GaussianMoment volume S (D).N (fun x => f x * χ x) := by
  refine ⟨c, hc, ?_⟩
  simpa only [Real.rpow_zero, mul_one, mul_assoc, norm_mul, weight_norm,
    mul_comm (Real.exp _)] using hi

variable (T : (fundamentalDyadicCone (K := K)).ThetaData volume) {A τ C c : ℝ}

theorem upper (hχ : ∀ x ∈ fundamentalCone K, ‖T.χ x‖ ≤ A * mixedEmbedding.norm x ^ τ)
    (hC : 0 ≤ C) (hc : 0 < c) (hf : ∀ x ∈ fundamentalCone K, 1 ≤ mixedEmbedding.norm x →
      ‖(T.f x : ℂ)‖ ≤ C * Real.exp (-(c * (mixedEmbedding.norm x ^ ((finrank ℚ K : ℝ)⁻¹)) ^ 2))) :
    GaussianMoment volume (D).upper (D).N (fun x => T.f x * T.χ x) := by
  have hn : 0 < (finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  let b := c / 2 / (finrank ℚ K : ℝ) ^ 2
  have hm : AEStronglyMeasurable (fun x => weight b ((D).N x) * T.f x * T.χ x)
      (volume.restrict (D).upper) := by
    simp_rw [mul_assoc]
    exact (measurable_weight b).aestronglyMeasurable.mul T.aestronglyMeasurable_f
  exact of_weight (by dsimp [b]; positivity : 0 < b)
    (integrableOn_upper_of_decay (f := fun x => weight b ((D).N x) * T.f x) hm hC (half_pos hc)
      (fun x hx hx' => absorb hx' hn hC hc (hf x hx hx')) hχ 0)

theorem lower (hχ : ∀ x ∈ fundamentalCone K, ‖T.χ x‖ ≤ A * mixedEmbedding.norm x ^ τ)
    (hC : 0 ≤ C) (hc : 0 < c) (hg : ∀ x ∈ fundamentalCone K, mixedEmbedding.norm x ≤ 1 →
      ‖(T.g x : ℂ)‖ ≤ C * Real.exp (-(c * ((mixedEmbedding.norm x ^ ((finrank ℚ K : ℝ)⁻¹))⁻¹) ^ 2))) :
    GaussianMoment volume (D).lower (D).N (fun x => T.g x * T.χ x) := by
  have hn : 0 < (finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  let b := c / 2 / (finrank ℚ K : ℝ) ^ 2
  have hm : AEStronglyMeasurable (fun x => weight b ((D).N x) * T.g x * T.χ x)
      (volume.restrict (D).lower) := by
    simp_rw [mul_assoc]
    exact (measurable_weight b).aestronglyMeasurable.mul T.aestronglyMeasurable_g
  refine of_weight (by dsimp [b]; positivity : 0 < b)
    (integrableOn_lower_of_decay (g := fun x => weight b ((D).N x) * T.g x) hm hC (half_pos hc)
      (fun x hx hx' => ?_) hχ 0)
  have hx0 := fundamentalCone.norm_pos_of_mem hx
  have h := absorb (z := T.g x) ((one_le_inv₀ hx0).mpr hx') hn hC hc
    (by rw [Real.inv_rpow hx0.le]; exact hg x hx hx')
  rw [Real.inv_rpow hx0.le, weight, Real.log_inv, neg_sq] at h
  exact h

end Langlands.TraceFormula.Ordinary.OutsideRatios.GaussianMoment
