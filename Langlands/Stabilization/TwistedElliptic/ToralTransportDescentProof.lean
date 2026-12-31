import Langlands.Stabilization.TwistedElliptic.ToralTransportDescent
import Langlands.Stabilization.TwistedElliptic.ToralCentralDescentProof
import Langlands.Stabilization.TwistedElliptic.ToralObstructionProof

/-! # Descent conjugators on the geometric representative -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 Endoscopy Endoscopy.SimultaneousTransfer
open InnerFormTransport PrenormTransport

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace ToralTransportDescent

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}
  {q : Geom L.group} (Y : EndoscopicTorus L) (d : Geom L.group)

private theorem center (hs : D.IsSpecialPoint q)
    (hr : (geomChart L.twist).conj d q ∈ Y.incl.range)
    {b : Geom L.group} (hb : b ∈ L.centerJ q) :
    d⁻¹ * b * d ∈ Y.incl.range ∧ d⁻¹ * b * d ∈ L.centerJ ((geomChart L.twist).conj d q) := by
  have hc (z : Geom L.group) (hz : z ∈ L.I q) : b * z = z * b := by
    obtain ⟨A,rfl,_⟩ := hs
    exact (show z * b = b * z from hb.2 _ ((specialCentre L _ A.quasiSemisimple).1 hz)).symm
  have ht : d⁻¹ * b * d ∈ Y.incl.range := by
    apply Y.mem_range_of_centralizes_I hr
    intro t ht
    have h := hc _ ((I_conj L q d t).mp ht)
    calc
      _ = d⁻¹ * (b * (d * t * d⁻¹)) * d := by group
      _ = _ := by rw [h]; group
  refine ⟨ht, ?_⟩
  obtain ⟨v,hv⟩ := ht
  rw [← hv, ToralObstruction.center_iff Y hr v, hv, ← mul_assoc, mul_inv_cancel_left,
    mul_inv_cancel_right]
  exact hc

private theorem descent (hs : D.IsSpecialPoint q)
    (hr : (geomChart L.twist).conj d q ∈ Y.incl.range)
    (hu : ∀ σ : Gal F, d⁻¹ * (σ • d) ∈ Y.incl.range) (σ : Gal F) :
    let r := (geomChart L.twist).conj d q
    ∃ a : Y.Points, Y.incl a * (d⁻¹ * (σ • d))⁻¹ ∈ L.centerJ r ∧
      σ • r = D.z σ * (geomChart L.twist).conj (Y.incl a) r := by
  obtain ⟨b,hb,he⟩ := ToralCentralDescent.of_special hs σ
  obtain ⟨ht,hc⟩ := center Y d hs hr hb
  obtain ⟨a,ha⟩ := Y.incl.range.mul_mem ht (hu σ)
  refine ⟨a, ?_, ?_⟩
  · rw [ha, mul_inv_cancel_right]
    exact hc
  · rw [ha, mul_assoc (d⁻¹ * b), mul_inv_cancel_left]
    change σ • q = D.z σ * (b⁻¹ * q * geomAut L.twist b) at he
    change σ • (d⁻¹ * q * geomAut L.twist d) =
      D.z σ * ((d⁻¹ * b * (σ • d))⁻¹ * (d⁻¹ * q * geomAut L.twist d) *
        geomAut L.twist (d⁻¹ * b * (σ • d)))
    rw [smul_mul', smul_mul', smul_inv', smul_geomAut, he, ← mul_assoc,
      ← (commute_of_isCentralPoint (D.z_central σ) (σ • d)⁻¹).eq, map_mul, map_mul, map_inv]
    group

end ToralTransportDescent

theorem toralTransportDescent : ToralTransportDescentStatement.{u} := by
  intro F _ _ L G θ D q hs Y x d hx hu
  have h := ToralTransportDescent.descent Y d hs ⟨x,hx⟩ hu
  simp only [← hx] at h
  have hd : Y.ToralDescent D x := by
    intro σ
    obtain ⟨a,_,ha⟩ := h σ
    exact ⟨a,ha⟩
  exact ⟨hd,Y.rational_of_descent D (endoscopicTorusGeometric L Y) x hd,h⟩

end Langlands.Stabilization.TwistedElliptic
