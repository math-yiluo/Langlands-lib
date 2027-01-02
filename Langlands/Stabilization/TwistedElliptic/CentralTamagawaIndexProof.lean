import Langlands.Stabilization.TwistedElliptic.CentralZIndices
import Langlands.Stabilization.TwistedElliptic.CocenterTamagawaIndexProof
import Langlands.Stabilization.TwistedElliptic.ZExtensionConnectedOrderProof

/-! # The connected order identity for a central torus quotient -/

namespace Langlands.Stabilization.TwistedElliptic

open CentralSequence

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

/-- Descent of the connected order identity from a z-extension of the quotient. -/
theorem centralTamagawaIndex : CentralTamagawaIndexStatement.{u} := by
  intro F _ _ B H K k π hK h hK' hB hH x y z hx hy hz ox oy oz
  obtain ⟨A,C,Z,j,p,a,b,q,r,hp,hq,hr,hj,ha,e⟩ := h.z_square hK hB hH
  have hA := hq.source_reductive
  have hC := hr.source_reductive
  obtain ⟨y',hy',oy'⟩ := exists_order hA
  obtain ⟨z',hz',oz'⟩ := exists_order hC
  have ey := zExtensionConnectedOrder a q hq y' y oy' oy
  have ez := zExtensionConnectedOrder b r hr z' z oz' oz
  have he := liftingIndex_of_injective hp h hj hK' hA hC hB hH
    (inducedCentralLifting a q hq.induced (of_z hq) hA hB).2.2.1
  have hd := adelicIndex_square hq hr ha e
  have hl : (characterIndex k : ℝ) * characterIndex a = (characterIndex b : ℝ) * characterIndex j := by
    exact_mod_cast characterIndex_square hp hq hC hj ha
  obtain ⟨_,hE,hD,eq⟩ := cocenterTamagawaIndex j p hK hp hr.derived_simplyConnected
    hK' hA hC x y' z' hx hy' hz' ox oy' oz'
  rw [← he, ← hd, ey, ez]
  refine ⟨(centralRationalIndices k π h hK' hB hH).1, hE, hD, ?_⟩
  calc
    _ = (x * z' * liftingIndex p) * characterIndex b := by ac_rfl
    _ = y' * ((characterIndex b : ℝ) * characterIndex j) * adelicIndex p := by rw [eq]; ac_rfl
    _ = _ := by rw [← hl]; ac_rfl

end Langlands.Stabilization.TwistedElliptic
