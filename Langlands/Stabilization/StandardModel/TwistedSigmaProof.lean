import Langlands.Stabilization.StandardModel.TwistedQuotient

/-! # The twisted component comparison -/

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Endoscopy.Generic Endoscopy.Data Coefficient

universe u v

theorem twistedSigma : TwistedSigmaStatement.{u,v} := by
  intro h W _ P _ L ψ ht htors hr hc
  constructor
  · exact ⟨TwistedBarred.ofBarred L ψ ht htors hr.1 hc (ψ.barred hr h.2.1)⟩
  · intro B
    obtain ⟨g, hg⟩ := htors
    let s : twistedExtension L ψ := ⟨g, Subgroup.subset_closure (.inr hg)⟩
    rw [B.fibre_eq (g := s) hg]
    refine ⟨h.1 _ B.reductive _ ?_,
      h.constants_spec.2.2.1 _ B.reductive _ (B.proj s).property⟩
    constructor
    · intro y hy
      obtain ⟨z, _, hz⟩ := hy
      change z.val = y * (B.proj s).val⁻¹ at hz
      have hm := B.group.mul_mem z.property (B.proj s).property
      rwa [hz, inv_mul_cancel_right] at hm
    · intro y hy z hz
      have hm := (neutral B.group).mul_mem hz hy
      change z * y⁻¹ * (y * (B.proj s).val⁻¹) ∈ neutral B.group at hm
      rw [← mul_assoc, inv_mul_cancel_right] at hm
      exact hm

end Langlands.Stabilization.StandardModel
