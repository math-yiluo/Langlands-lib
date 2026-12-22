import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn

/-! # Smooth tests in shrinking chart balls -/

noncomputable section
set_option autoImplicit false
open Metric TopologicalSpace
open scoped ContDiff Distributions

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (L : E →L[ℝ] F) (x₀ : E) (b : ContDiffBump (0 : F))
  {K : Compacts E} (hK : ∀ x, dist (L x) (L x₀) ≤ b.rOut → x ∈ K)
  {R : ℝ} (hR : 1 ≤ R)

omit [FiniteDimensional ℝ F] in
include hR in
private theorem scaled_dist (x : E) : dist (R • L (x - x₀)) 0 = R * dist (L x) (L x₀) := by
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (zero_le_one.trans hR), map_sub, dist_eq_norm]

/-- The same bump at all scales `R ≥ 1`, as a complex test on a fixed compact support. -/
def scaledBumpTest (hK : ∀ x, dist (L x) (L x₀) ≤ b.rOut → x ∈ K) {R : ℝ} (hR : 1 ≤ R) :
    𝓓_{K}(E, ℂ) where
  toFun x := (b (R • L (x - x₀)) : ℂ)
  contDiff' := Complex.ofRealCLM.contDiff.comp (b.contDiff.comp
    (contDiff_const.smul (L.contDiff.comp (contDiff_id.sub contDiff_const))))
  zero_on_compl' := by
    intro x hx
    change (b (R • L (x - x₀)) : ℂ) = 0
    have hx' : b.rOut < dist (L x) (L x₀) := lt_of_not_ge fun h => hx (hK x h)
    rw [b.zero_of_le_dist (by
      rw [scaled_dist L x₀ hR]
      exact hx'.le.trans (le_mul_of_one_le_left dist_nonneg hR)), Complex.ofReal_zero]

theorem scaledBumpTest_nonneg (x : E) :
    ∃ t : ℝ, 0 ≤ t ∧ scaledBumpTest L x₀ b hK hR x = (t : ℂ) :=
  ⟨_, b.nonneg' (R • L (x - x₀)), rfl⟩

theorem scaledBumpTest_zero {x : E} (hx : b.rOut ≤ R * dist (L x) (L x₀)) :
    scaledBumpTest L x₀ b hK hR x = 0 := by
  change (b (R • L (x - x₀)) : ℂ) = 0
  rw [b.zero_of_le_dist (by rwa [scaled_dist L x₀ hR]), Complex.ofReal_zero]

theorem scaledBumpTest_one {x : E} (hx : R * dist (L x) (L x₀) ≤ b.rIn) :
    scaledBumpTest L x₀ b hK hR x = 1 := by
  change (b (R • L (x - x₀)) : ℂ) = 1
  rw [b.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, scaled_dist L x₀ hR]),
    Complex.ofReal_one]

/-- Each derivative through order `m` is bounded on all of `E` by `B R^m`. -/
theorem scaledBumpTest_bound (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (R : ℝ) (hR : 1 ≤ R) (k : ℕ), k ≤ m → ∀ x : E,
      ‖iteratedFDeriv ℝ k (scaledBumpTest L x₀ b hK hR : E → ℂ) x‖ ≤ B * R ^ m := by
  let f : F → ℂ := fun x => (b x : ℂ)
  have hf : ContDiff ℝ ∞ f := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hs : HasCompactSupport f := b.hasCompactSupport.comp_left Complex.ofReal_zero
  obtain ⟨C, hC, h⟩ := hs.exists_bound_iteratedFDeriv hf m
  refine ⟨C * (1 + ‖L‖) ^ m, by positivity, fun R hR k hk x => ?_⟩
  let T := R • L
  change ‖iteratedFDeriv ℝ k (fun z => (f ∘ T) (z - x₀)) x‖ ≤ _
  rw [iteratedFDeriv_comp_sub, T.iteratedFDeriv_comp_right hf _ (by simp)]
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hT : ‖T‖ ≤ (1 + ‖L‖) * R := by
    rw [show T = R • L from rfl, norm_smul, Real.norm_of_nonneg hR₀, add_mul, mul_comm R]
    exact le_add_of_nonneg_left (by positivity)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc, ← mul_pow]
  exact mul_le_mul (h k hk _) ((pow_le_pow_left₀ (norm_nonneg _) hT k).trans
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg _)) hR) hk))
    (by positivity) hC

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
