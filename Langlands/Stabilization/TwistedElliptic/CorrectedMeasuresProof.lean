import Langlands.Stabilization.TwistedElliptic.CorrectedMeasures
import Langlands.Stabilization.TwistedElliptic.EndoscopicMeasureProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicOrbitalReductionProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicOriginEllipticProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylProof
import Langlands.Stabilization.TwistedElliptic.EllipticIndexProof
import Langlands.Stabilization.TwistedElliptic.PairExpansionObstructionProof
import Langlands.Stabilization.TwistedElliptic.SplitMeasureProof
import Langlands.Stabilization.TwistedElliptic.StableGroupTransport

/-! # Normalization and class indices on both sets of conorms -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer Corrected Endoscopy.SimultaneousTransfer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}

namespace EllipticEndoscopy

variable (A : EllipticEndoscopy L)

/-- Fixed components inject into the geometric components. -/
theorem finite_components (p : Geom A.M.group) : Finite (A.Components p) := by
  let j := (geomEquiv A.M.group).symm
  let I := stablePoints A.geomReductive (Iso.refl _) (j p)
  let Z := (rationalTwist (Iso.refl (overClosure A.M.group))).centralizer (j p)
  have hZ (x : Geom A.M.group) (hx : x⁻¹ * p * x = p) : j x ∈ Z := by
    change (j x)⁻¹ * j p * j x = j p
    rw [← map_inv, ← map_mul, ← map_mul, hx]
  let f : A.Components p → Quotient (QuotientGroup.rightRel (I.subgroupOf Z)) :=
    fun c => Quotient.mk _ ⟨j c.property.choose, hZ _ c.property.choose_spec.1.1⟩
  have : Finite (Quotient (QuotientGroup.rightRel (I.subgroupOf Z))) :=
    (Nat.card_pos_iff.mp (stableCentralizer A.geomReductive (Iso.refl _) (j p)).2.2.2.2.2.2.2).2
  refine Finite.of_injective f ?_
  intro c d h
  apply Subtype.ext
  rw [← c.property.choose_spec.2, ← d.property.choose_spec.2]
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  have hm := QuotientGroup.rightRel_apply.mp (Quotient.exact h)
  rw [Subgroup.mem_subgroupOf] at hm
  rw [mem_stableGroup_iff, map_mul, map_inv]
  exact hm

/-- The identity contributes to the fixed components at every geometric point. -/
theorem index_pos (p : Geom A.M.group) : 0 < A.index p := by
  have : Nonempty (A.Components p) := by
    refine ⟨⟨Quotient.mk _ 1, 1, ⟨by simp, fun σ => ?_⟩, rfl⟩⟩
    simp
  have := A.finite_components p
  exact Nat.card_pos

/-- Construct the normalized measures at the original conorms directly from
an elliptic origin and a stable measure system on its twisted group. -/
theorem normalized_measures (hG : IsConnectedReductive G) (D : TwistedInnerForm θ L)
    (hr : SplitRegular θ) (ha : EndoscopicAutomorphismStatement.{u}) :
    Nonempty (A.Measures D ha) := by
  obtain ⟨n, hn⟩ := (endoscopicMeasureStatement hG hr D A).exists
  obtain ⟨dg, hg⟩ := (connectedTamagawa A.M.reductive).2.2.2.exists
  obtain ⟨dz, hz⟩ := (splitMeasureStatement A.M.reductive (Iso.refl _)).1.exists
  have h (z : A.ConormClasses D ha) : Nonempty (A.OrbitalData D z.val.out) := by
    obtain ⟨U, hU⟩ := z.property
    obtain ⟨φ, hφ⟩ := A.exists_adjoint D z.val.out
    let o : A.Origin D z.val.out := ⟨φ, hφ, endoscopicOriginElliptic hG D A _ U hU φ hφ,
      splitRegular_adjoint A.M.reductive z.val.out.val hφ⟩
    obtain ⟨N⟩ := StableMeasures.exists_of_transport A.M.reductive o.φ
    let p : EllipticPoint A.M.reductive o.φ := ⟨1, o.elliptic⟩
    exact ⟨⟨o, N.resolution p, N.dx p, N.normalized p⟩⟩
  exact ⟨⟨n, hn, dg, hg, dz, hz, fun z => (h z).some⟩⟩

end EllipticEndoscopy

/-- Add the extra orbits while keeping the normalization of the original system. -/
theorem correctedMeasures : CorrectedMeasuresStatement.{u} := by
  intro F _ _ G hG θ L D hr ω J Q ha H
  refine ⟨⟨fun B => H.extend B (B.val.normalized_measures hG D hr ha).some⟩, ?_⟩
  intro M N m B
  exact ⟨(m B).base.coefficient_pos M N splitCentreStatement endoscopicWeyl hr ellipticIndex,
    ((m B).base.ratio_spec M splitCentreStatement).1,
    fun z => B.val.index_pos z.val.out.val, fun z => B.val.index_pos z.val.out.val⟩

end Langlands.Stabilization.TwistedElliptic
