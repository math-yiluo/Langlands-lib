import Langlands.TraceFormula.Ordinary.WeightedCharacter.PolarFactors
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.Deriv.Star
import Langlands.TraceFormula.Ordinary.WeightedCharacter.AxisRatioProof

/-! # Balancing the residual analytic unit by reflection -/

noncomputable section
open Filter
open scoped Topology ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

namespace PolarFactors

private theorem residual {q σ μ : ℂ → ℂ}
    (hσ : AnalyticOnNhd ℂ σ (Set.range axis))
    (he : ∀ t, ∀ᶠ z in 𝓝 (axis t), μ z = q z ^ 2 * σ z)
    (hq : ∀ t, ∀ᶠ x in 𝓝[≠] t, q (axis x) ≠ 0)
    (hb : ∃ C : ℝ, ∀ t, ‖q (axis t)‖ ^ 2 ≤ C * ‖μ (axis t)‖) (t : ℝ) :
    σ (axis t) ≠ 0 := by
  obtain ⟨C, hC⟩ := hb
  have hc : Tendsto (fun x => C * ‖σ (axis x)‖) (𝓝[≠] t) (𝓝 (C * ‖σ (axis t)‖)) :=
    tendsto_const_nhds.mul (((hσ _ ⟨t,rfl⟩).continuousAt.tendsto.comp
      (analyticAt_axis t).continuousAt.tendsto).norm.mono_left nhdsWithin_le_nhds)
  have h : 1 ≤ C * ‖σ (axis t)‖ := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hc
    filter_upwards [hq t] with x hx
    have h₁ := hC x
    rw [(he x).self_of_nhds, norm_mul, norm_pow, mul_left_comm] at h₁
    exact (mul_le_mul_iff_right₀ (pow_pos (norm_pos_iff.mpr hx) 2)).mp
      (by simpa only [mul_one] using h₁)
  intro hz
  norm_num [hz] at h

private theorem reflection (t : ℝ) : -conj (axis t) = axis t := by
  simp [axis]

private theorem reflected {σ : ℂ → ℂ} {t : ℝ} (hσ : AnalyticAt ℂ σ (axis t)) :
    AnalyticAt ℂ (fun z => conj (σ (-conj z))) (axis t) := by
  have h : AnalyticAt ℂ (fun z => σ (-z)) (conj (axis t)) :=
    hσ.comp_of_eq (analyticAt_id.neg) (reflection t)
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have hc : ContinuousAt (conj : ℂ → ℂ) (axis t) := Complex.continuous_conj.continuousAt
  filter_upwards [hc.eventually (Complex.analyticAt_iff_eventually_differentiableAt.mp h)]
    with z hz
  exact differentiableAt_conj_conj_iff.mpr hz

private def balance (σ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (σ z * conj (σ (-conj z))) ^ ((1/4 : ℝ) : ℂ)

private theorem balance_analytic {σ : ℂ → ℂ} {t : ℝ}
    (hσ : AnalyticAt ℂ σ (axis t)) (hn : σ (axis t) ≠ 0) :
    AnalyticAt ℂ (balance σ) (axis t) := by
  refine (hσ.mul (reflected hσ)).cpow analyticAt_const ?_
  change σ (axis t) * conj (σ (-conj (axis t))) ∈ Complex.slitPlane
  rw [reflection, Complex.mul_conj, Complex.ofReal_mem_slitPlane, Complex.normSq_eq_norm_sq]
  exact pow_pos (norm_pos_iff.mpr hn) 2

private theorem balance_norm (σ : ℂ → ℂ) (t : ℝ) :
    ‖balance σ (axis t)‖ ^ 2 = ‖σ (axis t)‖ := by
  rw [balance, reflection, Complex.norm_cpow_real, norm_mul, Complex.norm_conj, ← sq,
    ← Real.rpow_two ‖σ (axis t)‖, ← Real.rpow_mul (norm_nonneg _),
    ← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
  norm_num

private theorem opposite {q u v μ : ℂ} (hq : q ≠ 0) (hu : u ≠ 0)
    (hp : μ = (‖μ‖ : ℂ)) (he : μ = q ^ 2 * (u * v)) (hn : ‖u‖ ^ 2 = ‖u * v‖) :
    (q * v)⁻¹ = conj ((q * u)⁻¹) := by
  rw [map_inv₀]
  congr 1
  apply mul_left_cancel₀ (mul_ne_zero hq hu)
  calc
    q * u * (q * v) = μ := by rw [he]; ring
    _ = (‖μ‖ : ℂ) := hp
    _ = q * u * conj (q * u) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, mul_pow, hn, he,
        norm_mul, norm_pow]

private theorem order {q u : ℂ → ℂ} (t : ℝ)
    (hq : ∀ᶠ x in 𝓝[≠] t, q (axis x) ≠ 0) (hu : ∀ x, u (axis x) ≠ 0) :
    meromorphicOrderAt (polarFactor q u) (axis t) ≠ ⊤ := by
  have ha := axis_tendsto_punctured t
  intro h
  obtain ⟨x, hx, hz⟩ := (hq.and (ha.eventually (meromorphicOrderAt_eq_top_iff.mp h))).exists
  exact (inv_ne_zero (mul_ne_zero hx (hu x))) hz

private theorem translated {q u : ℂ → ℂ} {t : ℝ} (hq : AnalyticAt ℂ q (axis t))
    (hu : AnalyticAt ℂ u (axis t)) (hn : q (axis t) ≠ 0) (hn' : u (axis t) ≠ 0) :
    AnalyticAt ℝ (fun x => polarFactor q u (axis (t + x))) 0 := by
  have h : AnalyticAt ℂ (polarFactor q u) (axis t) := (hq.mul hu).inv (mul_ne_zero hn hn')
  have H : AnalyticAt ℝ (fun x => axis (t + x)) 0 :=
    (analyticAt_axis t).comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
  exact h.restrictScalars.comp_of_eq H (by simp)

end PolarFactors

open PolarFactors

theorem polarFactors : PolarFactorsStatement := by
  intro q σ μ hq hσ he hn hp hb
  have hne := residual hσ he hn hb
  let u := balance σ
  let v := fun z => σ z / u z
  have hu : AnalyticOnNhd ℂ u (Set.range axis) := by
    rintro _ ⟨t,rfl⟩
    exact balance_analytic (hσ _ ⟨t,rfl⟩) (hne t)
  have hnorm : ∀ t, ‖u (axis t)‖ ^ 2 = ‖σ (axis t)‖ := balance_norm σ
  have hu' : ∀ t, u (axis t) ≠ 0 := by
    intro t h
    have := hnorm t
    simp [h] at this
    exact (norm_ne_zero_iff.mpr (hne t)) this.symm
  have hv : AnalyticOnNhd ℂ v (Set.range axis) := by
    rintro _ ⟨t,rfl⟩
    exact (hσ _ ⟨t,rfl⟩).div (hu _ ⟨t,rfl⟩) (hu' t)
  have hv' : ∀ t, v (axis t) ≠ 0 := fun t => div_ne_zero (hne t) (hu' t)
  have huv : ∀ t, ∀ᶠ z in 𝓝 (axis t), u z * v z = σ z := by
    intro t
    filter_upwards [(hu _ ⟨t,rfl⟩).continuousAt.eventually_ne (hu' t)] with z hz
    exact mul_div_cancel₀ _ hz
  have hμ : ∀ t, ∀ᶠ z in 𝓝 (axis t), μ z = (polarFactor q u z * polarFactor q v z)⁻¹ := by
    intro t
    filter_upwards [he t, huv t] with z hz hz'
    rw [hz, ← hz', polarFactor, polarFactor, ← mul_inv, inv_inv]
    ring
  refine ⟨u, v, hu, hv, ?_, ?_, hμ, ?_⟩
  · intro t
    refine ⟨hu' t, hv' t, hnorm t, ?_⟩
    rw [show v (axis t) = σ (axis t) / u (axis t) from rfl, norm_div, div_pow, hnorm,
      sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (hne t))]
  · refine ⟨fun z hz => ((hq z hz).mul (hu z hz)).meromorphicAt.inv,
      fun z hz => ((hq z hz).mul (hv z hz)).meromorphicAt.inv, fun t => ?_⟩
    refine ⟨order t (hn t) hu', ?_⟩
    filter_upwards [hn t] with x hx
    apply opposite hx (hu' x) (hp x)
    · rw [(huv x).self_of_nhds, (he x).self_of_nhds]
    · rw [(huv x).self_of_nhds, hnorm]
  · intro t ht
    refine ⟨translated (hq _ ⟨t,rfl⟩) (hu _ ⟨t,rfl⟩) ht (hu' t),
      translated (hq _ ⟨t,rfl⟩) (hv _ ⟨t,rfl⟩) ht (hv' t), ?_, ?_, ?_⟩
    · simpa only [add_zero, polarFactor] using inv_ne_zero (mul_ne_zero ht (hu' t))
    · simpa only [add_zero, polarFactor] using inv_ne_zero (mul_ne_zero ht (hv' t))
    · exact Eventually.of_forall fun x => (hμ (t + x)).self_of_nhds

end Langlands.TraceFormula.Ordinary.WeightedCharacter
