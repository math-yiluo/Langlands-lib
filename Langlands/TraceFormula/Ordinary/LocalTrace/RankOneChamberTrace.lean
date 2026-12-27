import Langlands.TraceFormula.Ordinary.WeightedCharacter.AnalyticWeightProof
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RegularNormalizationProof
import Langlands.TraceFormula.Ordinary.WeightedCharacter.LeviWeightsProof

/-! # The product of two chamber traces in relative rank one -/

noncomputable section
set_option autoImplicit false

open Langlands.GMFamily Filter
open scoped Topology

namespace Langlands.TraceFormula.Ordinary.LocalTrace

open WeightedCharacter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- A scalar chamber family near zero with specified common trace at zero. -/
structure ChamberTrace (R : Finset E) (a : Submodule ℝ E) where
  plain : ℂ
  chamber : Finset E → StrongDual ℝ a → ℂ
  germ : IsFamilyGerm R a chamber
  at_zero : ∀ S ∈ parabolics R a, chamber S 0 = plain

namespace ChamberTrace

variable (c d : ChamberTrace R a)

/-- The weighted trace obtained by summing over parabolics before passing to the limit. -/
def weighted : ℂ := weight R a c.chamber

/-- The chamber product in a common real parameter for two local factors. -/
def pair : ChamberTrace R a where
  plain := c.plain * d.plain
  chamber := familyMul a c.chamber d.chamber
  germ := c.germ.mul d.germ
  at_zero S hS := by rw [familyMul, c.at_zero S hS, d.at_zero S hS]

theorem hasWeight (hR : IsRootSet R) (ha : IsLeviSpace R a) :
    HasWeight R a c.chamber c.weighted :=
  (LeviWeights.hasWeight_iff hR ha c.germ _).mpr rfl

private theorem differentiable_ray (ξ : StrongDual ℝ a) {S : Finset E} (hS : S ∈ parabolics R a) :
    DifferentiableAt ℝ (fun t : ℝ => c.chamber S (t • ξ)) 0 := by
  obtain ⟨f, hf, he⟩ := c.germ
  have h : c.chamber S =ᶠ[𝓝 0] f S := he.mono fun _ h => h S hS
  have hc : DifferentiableAt ℝ (c.chamber S) 0 :=
    ((hf.1 S hS).differentiable (by simp) 0).congr_of_eventuallyEq h
  have hc' : DifferentiableAt ℝ (c.chamber S) ((0 : ℝ) • ξ) := by simpa
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight ξ
  exact hc'.comp (f := L) 0 L.differentiableAt

variable (hR : IsRootSet R) (ha : IsLeviSpace R a)
  (hr : Module.finrank ℝ (relativeSpace R a) = 1)

include hR ha hr in
/-- Smoothness of the germ suffices for the first-order ray formula. -/
theorem weighted_eq_sum_deriv {ξ : StrongDual ℝ a}
    (hξ : ∀ S ∈ parabolics R a, theta a S ξ ≠ 0) :
    c.weighted = ∑ S ∈ parabolics R a,
      deriv (fun t : ℝ => c.chamber S (t • ξ)) 0 * (theta a S ξ)⁻¹ := by
  have hd : HasDerivAt (raySum R a ξ c.chamber)
      (∑ S ∈ parabolics R a,
        deriv (fun t : ℝ => c.chamber S (t • ξ)) 0 * (theta a S ξ)⁻¹) 0 := by
    unfold raySum
    apply HasDerivAt.fun_sum
    intro S hS
    exact (c.differentiable_ray ξ hS).hasDerivAt.mul_const _
  have ht := (c.hasWeight hR ha).ray_tendsto hR ha hξ
  simp only [hr, pow_one] at ht
  have ht₀ : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hzero : raySum R a ξ c.chamber 0 = 0 := by
    apply tendsto_nhds_unique (hd.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0))
    have h := ht₀.smul ht
    rw [zero_smul] at h
    apply h.congr'
    filter_upwards [eventually_mem_nhdsWithin] with t ht'
    exact smul_inv_smul₀ (show t ≠ 0 from ht') _
  rw [hasDerivAt_iff_tendsto_slope] at hd
  apply tendsto_nhds_unique ht
  exact hd.congr fun t => by simp [slope, hzero]

include hR ha hr in
/-- In rank one exactly one local factor is weighted in each term. -/
theorem weighted_pair :
    (c.pair d).weighted = c.weighted * d.plain + c.plain * d.weighted := by
  obtain ⟨ξ, hξ⟩ := (dense_theta_domain hR ha).nonempty
  rw [(c.pair d).weighted_eq_sum_deriv hR ha hr hξ, c.weighted_eq_sum_deriv hR ha hr hξ,
    d.weighted_eq_sum_deriv hR ha hr hξ, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hd := ((c.differentiable_ray ξ hS).hasDerivAt.mul
    (d.differentiable_ray ξ hS).hasDerivAt).deriv
  simp only [Pi.mul_def, zero_smul, c.at_zero S hS, d.at_zero S hS] at hd
  simp only [pair, familyMul]
  rw [hd]
  ring

end ChamberTrace

end Langlands.TraceFormula.Ordinary.LocalTrace
