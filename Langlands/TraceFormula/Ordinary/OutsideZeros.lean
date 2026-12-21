import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Liouville

/-! # Polynomial counts of real zeros from bounds for entire functions -/

noncomputable section
set_option autoImplicit false
open Filter Classical Set Metric MeromorphicOn
open scoped Topology

namespace Langlands.TraceFormula.Ordinary.OutsideRatios

/-- An entire function of at most finite order, allowing the zero function. -/
def EntireOfFiniteOrder (f : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ f univ ∧ ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧
    ∀ z, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ d)

namespace EntireOfFiniteOrder

variable {f g : ℂ → ℂ} {c : ℂ}

private theorem common_bound (hf : EntireOfFiniteOrder f) (hg : EntireOfFiniteOrder g) :
    ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ z, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ d) ∧
      ‖g z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ d) := by
  obtain ⟨A, a, ha, hfa⟩ := hf.2
  obtain ⟨B, b, hb, hgb⟩ := hg.2
  refine ⟨A + B, a + b, by positivity, fun z =>
    ⟨(hfa z).trans (Real.exp_le_exp.mpr ?_), (hgb z).trans (Real.exp_le_exp.mpr ?_)⟩⟩
  · exact mul_le_mul (le_add_of_nonneg_right hb)
      (pow_le_pow_right₀ (by simp) (Nat.le_add_right _ _)) (by positivity) (by positivity)
  · exact mul_le_mul (le_add_of_nonneg_left ha)
      (pow_le_pow_right₀ (by simp) (Nat.le_add_left _ _)) (by positivity) (by positivity)

theorem mul (hf : EntireOfFiniteOrder f) (hg : EntireOfFiniteOrder g) :
    EntireOfFiniteOrder (fun z => f z * g z) := by
  obtain ⟨C, d, hc, h⟩ := common_bound hf hg
  refine ⟨hf.1.mul hg.1, C + C, d, by positivity, fun z => ?_⟩
  rw [norm_mul, add_mul, Real.exp_add]
  exact mul_le_mul (h z).1 (h z).2 (norm_nonneg _) (Real.exp_pos _).le

theorem sub (hf : EntireOfFiniteOrder f) (hg : EntireOfFiniteOrder g) :
    EntireOfFiniteOrder (fun z => f z - g z) := by
  obtain ⟨C, d, hc, h⟩ := common_bound hf hg
  refine ⟨hf.1.sub hg.1, C + 1, d, by positivity, fun z => ?_⟩
  have hp : 1 ≤ (1 + ‖z‖) ^ d := one_le_pow₀ (by simp)
  refine (norm_sub_le _ _).trans ((add_le_add (h z).1 (h z).2).trans ?_)
  rw [add_mul, Real.exp_add, one_mul, ← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((1 + ‖z‖) ^ d)])
    (Real.exp_pos _).le

theorem pow_four (hf : EntireOfFiniteOrder f) : EntireOfFiniteOrder (fun z => f z ^ 4) := by
  convert (hf.mul hf).mul (hf.mul hf) using 1
  funext z
  ring

private theorem norm_of_sphere {z : ℂ} {r : ℝ} (hz : z ∈ sphere c r) : ‖z‖ ≤ r + ‖c‖ := by
  rw [← mem_sphere.mp hz, dist_eq_norm]
  exact (congrArg norm (sub_add_cancel z c)).symm.le.trans (norm_add_le _ _)

/-- Apply the Cauchy estimate on circles of radius one. -/
theorem derivative (hf : EntireOfFiniteOrder f) : EntireOfFiniteOrder (deriv f) := by
  obtain ⟨C, d, hc, h⟩ := hf.2
  refine ⟨fun z _ => (hf.1 z trivial).deriv, C * 2 ^ d, d, by positivity, fun z => ?_⟩
  have hd : Differentiable ℂ f := fun w => (hf.1 w trivial).differentiableAt
  rw [← div_one (Real.exp _)]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos hd.diffContOnCl
  intro w hw
  refine (h w).trans (Real.exp_le_exp.mpr ?_)
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith [norm_of_sphere hw, norm_nonneg z]) _) hc

private theorem mem_support_of_zero (hf : EntireOfFiniteOrder f) (hc : f c ≠ 0)
    {z : ℂ} {r : ℝ} (hz : z ∈ closedBall c r) (h : f z = 0) :
    z ∈ Function.support (divisor f (closedBall c r)) := by
  have hm := hf.1.meromorphicOn
  have hn := hm.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (mem_univ c) (mem_univ z) ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero
      (hm c trivial)).mpr (eventually_nhdsWithin_of_eventually_nhds
        ((hf.1 c trivial).continuousAt.eventually_ne hc)))
  have hm' : MeromorphicOn f (closedBall c r) := fun x _ => hm x trivial
  rw [Function.mem_support, MeromorphicOn.divisor_apply hm' hz, ne_eq,
    WithTop.untop₀_eq_zero]
  refine fun he => ?_
  obtain ⟨w, hw, ht⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero
    (hm z trivial) (he.resolve_right hn)
  exact hw ((tendsto_nhds_unique ht ((hf.1 z trivial).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds)).trans h)

/-- Count distinct real zeros in a closed disk by its divisor sum. The finite
set may also contain the real parts of nonreal zeros. -/
theorem count_disk (hf : EntireOfFiniteOrder f) (hc : f c ≠ 0) {r M : ℝ} (hr : 0 < r)
    (hM : 1 ≤ M) (hb : ∀ z ∈ sphere c (2 * r), ‖f z‖ ≤ M) :
    ∃ s : Finset ℝ, (s.card : ℝ) ≤ Real.log (M / ‖f c‖) / Real.log 2 ∧
      ∀ x : ℝ, (x : ℂ) ∈ closedBall c r → f x = 0 → x ∈ s := by
  have hR : 0 < 2 * r := by positivity
  have hj := AnalyticOnNhd.sum_divisor_le (r := r) (R := 2 * r)
    (abs_pos.mpr hr.ne') (by rw [abs_of_pos hr, abs_of_pos hR]; linarith) hM
    (hf.1.mono (subset_univ _)) hc (by rw [abs_of_pos hR]; exact hb)
  rw [abs_of_pos hr, mul_div_cancel_right₀ _ hr.ne'] at hj
  let D := divisor f (closedBall c r)
  have hfin := D.finiteSupport (isCompact_closedBall c r)
  let t := hfin.toFinset
  have he : Function.support D = (t : Set ℂ) := hfin.coe_toFinset.symm
  refine ⟨t.image Complex.re, ?_, fun x hx h => Finset.mem_image.mpr
    ⟨(x : ℂ), he.subset (hf.mem_support_of_zero hc hx h), rfl⟩⟩
  have hcard : (t.card : ℤ) ≤ ∑ᶠ z, D z := by
    rw [finsum_eq_sum_of_support_subset _ he.subset]
    have hn (z) (hz : z ∈ t) : 1 ≤ D z := by
      have hne : D z ≠ 0 := (show z ∈ Function.support D by rw [he]; exact hz)
      have hge : 0 ≤ D z := (hf.1.mono (subset_univ (closedBall c r))).divisor_nonneg z
      omega
    simpa using Finset.sum_le_sum hn
  exact (Nat.cast_le.mpr Finset.card_image_le).trans ((by exact_mod_cast hcard :
    (t.card : ℝ) ≤ ((∑ᶠ z, D z : ℤ) : ℝ)).trans hj)

/-- Polynomially many real zeros on growing symmetric intervals. -/
theorem count_real (hf : EntireOfFiniteOrder f) (hc : f c ≠ 0) :
    ∃ (K : ℝ) (d : ℕ), 0 ≤ K ∧ ∀ n : ℕ, ∃ s : Finset ℝ,
      (s.card : ℝ) ≤ K * (1 + n) ^ d ∧
        ∀ x ∈ Ioo (-(1 + n : ℝ)) (1 + n : ℝ), f x = 0 → x ∈ s := by
  obtain ⟨C, d, hC, hb⟩ := hf.2
  let B := C * (3 * (1 + ‖c‖)) ^ d
  have hB : 0 ≤ B := by unfold B; positivity
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(B + |Real.log ‖f c‖|) / Real.log 2, d, by positivity, fun n => ?_⟩
  let r := (1 + ‖c‖) * (1 + n : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have h₀ : 1 + ‖c‖ + (n : ℝ) ≤ r := by
    unfold r
    nlinarith [mul_nonneg (norm_nonneg c) (Nat.cast_nonneg (α := ℝ) n)]
  have hM : 1 ≤ Real.exp (B * (1 + n : ℝ) ^ d) := Real.one_le_exp_iff.mpr (by positivity)
  have he (z) (hz : z ∈ sphere c (2 * r)) : ‖f z‖ ≤ Real.exp (B * (1 + n : ℝ) ^ d) := by
    refine (hb z).trans (Real.exp_le_exp.mpr ?_)
    unfold B
    rw [mul_assoc C, ← mul_pow, mul_assoc (3 : ℝ)]
    change _ ≤ C * (3 * r) ^ d
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith [norm_of_sphere hz, Nat.cast_nonneg (α := ℝ) n]) _) hC
  obtain ⟨s, hcard, hs⟩ := hf.count_disk hc hr hM he
  refine ⟨s, hcard.trans ?_, fun x hx => hs x ?_⟩
  · rw [Real.log_div (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hc), Real.log_exp,
      div_mul_eq_mul_div, add_mul]
    have hpow : 1 ≤ (1 + n : ℝ) ^ d := one_le_pow₀ (by simp)
    exact div_le_div_of_nonneg_right (by
      linarith [neg_le_abs (Real.log ‖f c‖),
        le_mul_of_one_le_right (abs_nonneg (Real.log ‖f c‖)) hpow]) hlog.le
  · rw [mem_closedBall, dist_eq_norm]
    have hx' := abs_lt.mpr hx
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real, Real.norm_eq_abs]
    linarith

end EntireOfFiniteOrder
end Langlands.TraceFormula.Ordinary.OutsideRatios
