import Langlands.TraceFormula.Ordinary.WeightedCharacter.AnalyticWeight
import Langlands.LinearAlgebra.GMFamilyChamberCoordinates
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Analytic dependence of the weighted limit along a regular ray -/

noncomputable section
open Langlands.GMFamily Filter
open scoped Topology

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v

/-- A finite limit after division by a monomial extracts the corresponding coefficient. -/
theorem coefficient_of_tendsto {f : ℝ → ℂ} (hf : AnalyticAt ℝ f 0)
    (k : ℕ) {z : ℂ}
    (hz : Tendsto (fun t : ℝ => (t ^ k)⁻¹ • f t) (𝓝[≠] 0) (𝓝 z)) :
    z = (k.factorial : ℝ)⁻¹ • iteratedDeriv k f 0 := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  induction k using Nat.strong_induction_on generalizing z with
  | _ k ih =>
    have lower (i : ℕ) (hi : i < k) : (i.factorial : ℝ)⁻¹ • iteratedDeriv i f 0 = 0 := by
      have h := (ht.pow (k - i)).smul hz
      rw [zero_pow (Nat.sub_pos_of_lt hi).ne', zero_smul] at h
      symm
      apply ih i hi
      apply h.congr'
      filter_upwards [eventually_mem_nhdsWithin] with t ht'
      have hne : t ≠ 0 := ht'
      change t ^ (k - i) • ((t ^ k)⁻¹ • f t) = (t ^ i)⁻¹ • f t
      rw [smul_smul]
      congr 1
      calc
        _ = t ^ (k - i) * (t ^ (k - i) * t ^ i)⁻¹ := by
          rw [← pow_add, Nat.sub_add_cancel hi.le]
        _ = _ := by field_simp
    obtain ⟨F, hF, hsum⟩ := hf.exists_eventuallyEq_sum_add_pow_mul (k + 1)
    have h := tendsto_const_nhds (x := (k.factorial : ℝ)⁻¹ • iteratedDeriv k f 0)
      |>.add (ht.smul (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
    rw [zero_smul, add_zero] at h
    apply tendsto_nhds_unique hz
    apply h.congr'
    filter_upwards [eventually_mem_nhdsWithin, hsum.filter_mono nhdsWithin_le_nhds] with t ht' he
    have hne : t ≠ 0 := ht'
    have hlow : ∑ i ∈ Finset.range k, (t ^ i / (i.factorial : ℝ)) • iteratedDeriv i f 0 = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [div_eq_mul_inv, ← smul_smul, lower i (Finset.mem_range.mp hi), smul_zero]
    change _ + t • F t = (t ^ k)⁻¹ • f t
    rw [he, Finset.sum_range_succ, hlow, zero_add, smul_add, div_eq_mul_inv, pow_succ,
      ← smul_smul, ← smul_smul (t ^ k) t, inv_smul_smul₀ (pow_ne_zero k hne),
      inv_smul_smul₀ (pow_ne_zero k hne)]

/-- Partial differentiation in the ray variable preserves analyticity in the parameter. -/
theorem analyticAt_ray_deriv {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} (k : ℕ) {A : X × ℝ → ℂ} (hA : AnalyticAt ℝ A (x, 0)) :
    AnalyticAt ℝ (fun y => iteratedDeriv k (fun t => A (y, t)) 0) x := by
  induction k generalizing A with
  | zero =>
    simp only [iteratedDeriv_zero]
    exact hA.comp (f := fun y => (y, (0 : ℝ))) (analyticAt_id.prod analyticAt_const)
  | succ k ih =>
    let B (p : X × ℝ) := deriv (fun t => A (p.1, t)) p.2
    have he : B =ᶠ[𝓝 (x, 0)] (ContinuousLinearMap.apply ℝ ℂ ((0 : X), (1 : ℝ))) ∘
        fderiv ℝ A := by
      filter_upwards [hA.eventually_analyticAt] with p hp
      exact (hp.differentiableAt.hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2))).deriv
    have hB := (analyticAt_congr he).mpr
      (((ContinuousLinearMap.apply ℝ ℂ ((0 : X), (1 : ℝ))).analyticAt _).comp hA.fderiv)
    simp only [iteratedDeriv_succ']
    exact ih hB

section Chamber

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E}

theorem theta_ray (hR : IsRootSet R) (ha : IsLeviSpace R a) {S : Finset E}
    (hS : S ∈ parabolics R a) (ξ : StrongDual ℝ a) (t : ℝ) :
    theta a S (t • ξ) =
      (t : ℂ) ^ Module.finrank ℝ (relativeSpace R a) * theta a S ξ := by
  classical
  rw [Module.finrank_eq_card_basis (chamberBasis hR ha hS)]
  unfold theta thetaOf
  rw [mul_left_comm ((t : ℂ) ^ _)]
  congr 1
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp [mul_left_comm]

theorem HasWeight.ray_tendsto (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {ξ : StrongDual ℝ a} (hξ : ∀ S ∈ parabolics R a, theta a S ξ ≠ 0)
    {c : Finset E → StrongDual ℝ a → ℂ} {z : ℂ} (h : HasWeight R a c z) :
    Tendsto (fun t : ℝ => (t ^ Module.finrank ℝ (relativeSpace R a))⁻¹ • raySum R a ξ c t)
      (𝓝[≠] 0) (𝓝 z) := by
  have hr : Tendsto (fun t : ℝ => t • ξ) (𝓝[≠] 0)
      (𝓝[{Λ | ∀ S ∈ parabolics R a, theta a S Λ ≠ 0}] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using
        ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)).smul
          (tendsto_const_nhds (x := ξ)))
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    intro S hS
    have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    rw [theta_ray hR ha hS]
    exact mul_ne_zero (pow_ne_zero _ ht') (hξ S hS)
  unfold HasWeight at h
  apply (h.comp hr).congr
  intro t
  simp only [Function.comp_apply, cM, raySum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [theta_ray hR ha hS, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
    mul_inv_rev]
  ring

end Chamber

theorem analyticWeight : AnalyticWeightStatement.{u,v} := by
  intro E _ _ _ R a hR ha ξ hξ X _ _ c z x hc hz
  let A (p : X × ℝ) := raySum R a ξ (c p.1) p.2
  have hA : AnalyticAt ℝ A (x, 0) := by
    unfold A raySum
    apply Finset.analyticAt_fun_sum
    intro S hS
    refine AnalyticAt.mul ?_ analyticAt_const
    let L : X × ℝ →L[ℝ] X × StrongDual ℝ a :=
      (ContinuousLinearMap.fst ℝ X ℝ).prod ((ContinuousLinearMap.snd ℝ X ℝ).smulRight ξ)
    have hL := ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := X × ℝ)
      (F := X × StrongDual ℝ a) L (x, 0)
    exact (hc S hS).comp_of_eq hL (by simp [L])
  have he : z =ᶠ[𝓝 x] (fun y => rayWeight R a ξ (c y)) := by
    have hx : Tendsto (fun y => (y, (0 : ℝ))) (𝓝 x) (𝓝 (x, 0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hz, hx.eventually hA.eventually_analyticAt] with y hy hAy
    exact coefficient_of_tendsto
      (hAy.comp (f := fun t => (y, t)) (analyticAt_const.prod analyticAt_id)) _
      (hy.ray_tendsto hR ha hξ)
  refine ⟨he, (analyticAt_congr he).mpr ?_⟩
  unfold rayWeight
  let k := Module.finrank ℝ (relativeSpace R a)
  have hconst : AnalyticAt ℝ (fun _ : X => (k.factorial : ℝ)⁻¹) x := analyticAt_const
  exact hconst.smul (analyticAt_ray_deriv k hA)

end Langlands.TraceFormula.Ordinary.WeightedCharacter
