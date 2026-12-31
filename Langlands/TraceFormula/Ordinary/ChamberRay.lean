import Langlands.TraceFormula.Ordinary.RayControl
import Langlands.TraceFormula.Ordinary.ChamberOperators

/-! # Control of induced weights by individual chambers on one regular ray -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Langlands.GMFamily Filter
open scoped Classical Topology InnerProductSpace

namespace Langlands.TraceFormula.Ordinary.ChamberSplitting

open OutsideSplitting WeightedCharacter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {R : Finset E} {a U : Submodule ℝ E}

/-- A direction for approaching the origin on the dual of the Levi space. -/
structure ChamberRay (R : Finset E) (U : Submodule ℝ E) where
  vector : U
  regular : OffWalls R U (innerSL ℝ vector)

namespace ChamberRay

theorem nonempty (R : Finset E) (U : Submodule ℝ E) : Nonempty (ChamberRay R U) := by
  obtain ⟨v,hv⟩ := (show ∀ᶠ x in approach R U, OffWalls R U (innerSL ℝ x) from
    self_mem_nhdsWithin).exists
  exact ⟨⟨v,hv⟩⟩

variable (r : ChamberRay R U)

def dir : StrongDual ℝ U := innerSL ℝ r.vector

theorem tendsto : Tendsto (fun t : ℝ => t • r.vector) (𝓝[≠] 0) (approach R U) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)).smul
      (tendsto_const_nhds (x := r.vector)))
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  intro α hα hne
  simp only [map_smul, smul_apply, smul_eq_mul]
  exact mul_ne_zero ht (r.regular α hα hne)

theorem ray_limit (hR : IsRootSet R) (hU : IsLeviSpace R U) {c : Family U} {z : ℂ}
    (hz : Tendsto (fun y : U => cM R U c (innerSL ℝ y)) (approach R U) (𝓝 z)) :
    Tendsto (fun t : ℝ => (t ^ Module.finrank ℝ (relativeSpace R U))⁻¹ • raySum R U r.dir c t)
      (𝓝[≠] 0) (𝓝 z) := by
  apply (hz.comp r.tendsto).congr
  intro t
  simp only [Function.comp_apply, map_smul, cM, raySum, dir, Finset.smul_sum]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  rw [theta_ray hR hU hQ, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, mul_inv_rev]
  ring

variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y] {p : X → Y}

theorem controlled (hR : IsRootSet R) (hU : IsLeviSpace R U) {c : X → Family U} {z : X → ℂ}
    (hz : ∀ x, Tendsto (fun y : U => cM R U (c x) (innerSL ℝ y)) (approach R U) (𝓝 (z x)))
    (hc : ∀ Q ∈ parabolics R U, Nonempty (RayControl p (fun x t => c x Q (t • r.dir)))) :
    ControlledScalar p z := by
  have h : Nonempty (RayControl p (fun x => raySum R U r.dir (c x))) := by
    apply RayControl.sum (parabolics R U)
      (fun Q x t => c x Q (t • r.dir) * (theta U Q r.dir)⁻¹)
    intro Q hQ
    obtain ⟨D⟩ := hc Q hQ
    exact ⟨D.mul (RayControl.const p _)⟩
  exact h.some.controlled_limit _ fun x => r.ray_limit hR hU (hz x)

/-- Each chamber of the induced family needs only one chamber upstairs. -/
theorem controlled_induced (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hU : U ∈ leviSpaces R a) {c : X → Family a} (hf : ∀ x, IsFamily R a (c x))
    (hc : ∀ Q ∈ parabolics R a, Nonempty (RayControl p
      (fun x t => c x Q (extendParam U a (t • r.dir))))) :
    ControlledScalar p (fun x => inducedValue R a (c x) U) := by
  refine r.controlled hR ((mem_leviSpaces_iff hR ha U).mp hU).2
    (fun x => induced_limit hR ha (hf x) hU) ?_
  intro Q hQ
  by_cases h : ∃ Q' ∈ parabolics R a, Q ⊆ Q'
  · simp only [inducedFamily, dite_eq_left h]
    exact hc h.choose h.choose_spec.1
  · simp only [inducedFamily, dite_eq_right h]
    exact ⟨RayControl.const p 0⟩

theorem controlled_operator (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hU : U ∈ leviSpaces R a)
    {H : X → Type*} [∀ x, NormedAddCommGroup (H x)] [∀ x, InnerProductSpace ℂ (H x)]
    [∀ x, CompleteSpace (H x)] (T : ∀ x, Operators a (H x))
    (hf : ∀ x z y, IsFamily R a ((T x).matrix z y)) (v w : ∀ x, H x)
    (hc : ∀ Q ∈ parabolics R a, Nonempty (RayControl p
      (fun x t => ⟪v x, T x Q (extendParam U a (t • r.dir)) (w x)⟫_ℂ))) :
    ControlledScalar p (fun x => ⟪v x, (T x).induced R U (w x)⟫_ℂ) := by
  have he (x : X) := (T x).inner_induced hR ha (hf x) hU (v x) (w x)
  simp_rw [he]
  exact r.controlled_induced hR ha hU (fun x => hf x (v x) (w x)) hc

end ChamberRay
end Langlands.TraceFormula.Ordinary.ChamberSplitting
