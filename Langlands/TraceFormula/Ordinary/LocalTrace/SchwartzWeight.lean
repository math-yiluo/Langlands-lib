import Langlands.TraceFormula.Ordinary.CentralTest

/-! # Polynomial changes of the spherical weight in central Schwartz spaces -/

noncomputable section

open Langlands.HarishChandraSchwartz
open scoped ENNReal NNReal

namespace Langlands.TraceFormula.Ordinary.CentralSchwartz

variable {G : Type*} {Ξ Ψ σ : G → ℝ} (hΞ : ∀ g, 0 < Ξ g) (hΨ : ∀ g, 0 < Ψ g)
  (hσ : ∀ g, 0 ≤ σ g) {C : ℝ≥0} {d : ℕ} (h : ∀ g, Ξ g ≤ C * (1 + σ g)^d * Ψ g)

include hΞ hΨ hσ h in
/-- A polynomial loss of degree `d` in the weight costs `d` orders of decay. -/
theorem nu_le_of_polynomial (r : ℝ) (f : G → ℂ) :
    nu Ψ σ r f ≤ C * nu Ξ σ (r+d) f := by
  refine iSup_le fun g => ?_
  have hx := hΞ g
  have hy := hΨ g
  have hs : 0 < 1 + σ g := add_pos_of_pos_of_nonneg one_pos (hσ g)
  have hi : (Ψ g)⁻¹ ≤ C * (1 + σ g)^d * (Ξ g)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hx, inv_mul_eq_div, div_le_iff₀ hy]
    exact h g
  have hw : weight Ψ σ r g ≤ C * weight Ξ σ (r+d) g := by
    unfold weight
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg hs.le r)).trans_eq ?_
    rw [Real.rpow_add hs, Real.rpow_natCast]
    ring
  calc
    _ ≤ ‖f g‖ₑ * (C * weight Ξ σ (r+d) g) := mul_le_mul_right hw _
    _ = C * (‖f g‖ₑ * weight Ξ σ (r+d) g) := mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_right (enorm_mul_weight_le_nu f g) _

variable [Group G] {Z : Subgroup G} {ζ : Z →* Circle}

include hΞ hΨ hσ h in
private theorem level_le_of_polynomial (H : Subgroup G) :
    levelSubmodule Ξ σ Z ζ H ≤ levelSubmodule Ψ σ Z ζ H := by
  intro f hf
  obtain ⟨hk,hn,hz⟩ := mem_levelSubmodule_iff.mp hf
  exact mem_levelSubmodule_iff.mpr ⟨hk, fun r => (nu_le_of_polynomial hΞ hΨ hσ h r f).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (hn _)), hz⟩

variable [TopologicalSpace G]

private def levelChangeWeight (K : CompactOpenSubgroup G) :
    Level Ξ σ Z ζ K →ₗ[ℂ] Level Ψ σ Z ζ K :=
  Submodule.inclusion (level_le_of_polynomial hΞ hΨ hσ h K.toSubgroup)

include hΞ hΨ hσ h in
private theorem continuous_level_inclusion (K : CompactOpenSubgroup G) :
    Continuous (levelChangeWeight (ζ := ζ) hΞ hΨ hσ h K) := by
  refine WithSeminorms.continuous_of_continuous_comp (Level.withSeminorms K)
    (levelChangeWeight (ζ := ζ) hΞ hΨ hσ h K) fun r => ?_
  refine Seminorm.continuous_of_le (q := C • Level.seminorm K (r+d)) ?_ ?_
  · rw [FunLike.coe_smul]
    exact ((Level.withSeminorms (Ξ := Ξ) (σ := σ) (ζ := ζ) K).continuous_seminorm (r+d)).const_smul C
  · intro f
    have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (Level.nu_lt_top f (r+d)).ne) (nu_le_of_polynomial hΞ hΨ hσ h r f)
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at hb
    exact hb

variable [IsTopologicalGroup G] [Nonempty (CompactOpenSubgroup G)]

include hΞ hΨ hσ h in
theorem submodule_le_of_polynomial : submodule Ξ σ Z ζ ≤ submodule Ψ σ Z ζ := by
  intro f hf
  obtain ⟨K,hf⟩ := mem_submodule_iff.mp hf
  exact mem_submodule_iff.mpr ⟨K, level_le_of_polynomial hΞ hΨ hσ h _ hf⟩

private def weightInclusion : CentralSchwartz Ξ σ Z ζ →ₗ[ℂ] CentralSchwartz Ψ σ Z ζ :=
  Submodule.inclusion (submodule_le_of_polynomial hΞ hΨ hσ h)

/-- Identity on functions for a change of spherical weight with polynomial loss. -/
def changeWeight :
    CentralSchwartz Ξ σ Z ζ →L[ℂ] CentralSchwartz Ψ σ Z ζ where
  toLinearMap := weightInclusion hΞ hΨ hσ h
  cont := by
    apply (continuous_iff_continuous_comp (weightInclusion (ζ := ζ) hΞ hΨ hσ h)).mpr
    intro K
    exact (continuous_ofLevel (Ξ := Ψ) (σ := σ) (ζ := ζ) K).comp
      (continuous_level_inclusion hΞ hΨ hσ h K)

theorem changeWeight_apply (f : CentralSchwartz Ξ σ Z ζ) (g : G) :
    changeWeight hΞ hΨ hσ h f g = f g := rfl

set_option maxHeartbeats 800000 in
/-- Mutual polynomial comparison identifies the locally convex central Schwartz spaces. -/
def changeWeightEquiv {D : ℝ≥0} {e : ℕ}
    (h' : ∀ g, Ψ g ≤ D * (1 + σ g)^e * Ξ g) :
    CentralSchwartz Ξ σ Z ζ ≃L[ℂ] CentralSchwartz Ψ σ Z ζ :=
  ContinuousLinearEquiv.equivOfInverse (changeWeight hΞ hΨ hσ h) (changeWeight hΨ hΞ hσ h')
    (fun _ => ext fun _ => by rw [changeWeight_apply, changeWeight_apply])
    (fun _ => ext fun _ => by rw [changeWeight_apply, changeWeight_apply])

variable {D : ℝ≥0} {e : ℕ} (h' : ∀ g, Ψ g ≤ D * (1 + σ g)^e * Ξ g)

@[simp] theorem changeWeightEquiv_apply (f : CentralSchwartz Ξ σ Z ζ) (g : G) :
    changeWeightEquiv hΞ hΨ hσ h h' f g = f g := changeWeight_apply hΞ hΨ hσ h f g

@[simp] theorem changeWeightEquiv_symm_apply (f : CentralSchwartz Ψ σ Z ζ) (g : G) :
    (changeWeightEquiv hΞ hΨ hσ h h').symm f g = f g :=
  changeWeight_apply hΨ hΞ hσ h' f g

end Langlands.TraceFormula.Ordinary.CentralSchwartz
