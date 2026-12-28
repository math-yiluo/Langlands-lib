import Langlands.Stabilization.TwistedElliptic.SpecialInnerComparison
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormReduction

/-! # Multiplication of specified special conjugators -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy Centralizer PrenormTransport

universe u

namespace TwistedInnerForm.Identifies

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {D : TwistedInnerForm θ L} {q r s y z : Geom L.group}

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem trans (h : D.Identifies q r y) (h' : D.Identifies r s z)
    (hmid : ∀ B B' : LPair D, B.Special → B'.Special → B.point = B'.point →
      ∀ σ, B'.a σ * (B.a σ)⁻¹ ∈ L.I B.point) : D.Identifies q s (y * z) := by
  obtain ⟨hy, A, B, hA, hB, ha, hb, h⟩ := h
  obtain ⟨hz, B', C, hB', hC, hb', hc, h'⟩ := h'
  refine ⟨by rw [TwistedSpace.conj_mul, hy, hz], A, C, hA, hC, ha, hc, fun σ => ?_⟩
  have hm := hmid B B' hb hb' (hB.trans hB'.symm) σ
  rw [hB] at hm
  have ht := (L.I r).mul_mem (h' σ) hm
  rw [← hy, I_conj] at ht
  have e : y * z * C.a σ * (σ • (y * z))⁻¹ * (A.a σ)⁻¹ =
      y * (z * C.a σ * (σ • z)⁻¹ * (B'.a σ)⁻¹ * (B'.a σ * (B.a σ)⁻¹)) * y⁻¹ *
        (y * B.a σ * (σ • y)⁻¹ * (A.a σ)⁻¹) := by
    rw [smul_mul']
    group
  rw [e]
  exact (L.I q).mul_mem ht (h σ)

end TwistedInnerForm.Identifies

theorem specialIdentifies_of_centre (hc : SpecialCentreStatement.{u}) :
    SpecialIdentifiesStatement.{u} := by
  intro F _ _ G _ θ L D X Y Z y z h
  exact ⟨h.symm, fun h' => h.trans h' (LPair.cochain_ratio_mem_I_of_special hc)⟩

theorem specialCanonical_of_inner (hi : InnerCanonicalStatement.{u}) :
    SpecialCanonicalStatement.{u} := by
  intro F _ _ G _ θ L D X Y y h
  obtain ⟨C, hC⟩ := hi L.quasiSplit.isConnectedReductive Y.model _
    (h.innerComparison X.model Y.model) X.R Y.R
  refine ⟨C, ?_⟩
  have he : ⇑(geomIso ((overClosure L.group).innerIso ((geomEquiv L.group).symm y⁻¹))) =
      (fun g => y⁻¹ * g * y) := by
    funext g
    rw [InnerFormTransport.geomIso_innerIso, inv_inv]
  rwa [he] at hC

end Langlands.Stabilization.TwistedElliptic
