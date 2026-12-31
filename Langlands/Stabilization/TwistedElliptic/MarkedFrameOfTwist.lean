import Langlands.Stabilization.TwistedElliptic.MarkedQuotientDescent
import Langlands.Stabilization.TwistedElliptic.AdmissibleWeylTwist

/-! # Obtaining a geometric marking from a realization of the Weyl twist -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot TorusResolution Adelic EndoscopicTorus

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {A : EllipticEndoscopy L} {U : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "K" => AlgebraicClosure F
local notation "bc" => (GroupScheme.baseChange (toAlgebraicClosure F))

namespace MarkedIndex

theorem endoscopic_conjugate (A : EllipticEndoscopy L) (i : U.toGrp ⟶ A.M.group)
    (hi : IsMaximalTorus i) :
    ∃ (u : geometric U ≅ geometric A.I.T.coinv) (y : Geom A.M.group),
      (bc).map i ≫ (inner y).hom = CommGroupScheme.groupHom u.hom ≫ (bc).map A.H.i := by
  have h := A.M.reductive
  have := h.isAffineHom
  have := h.smooth
  have hi' := (maximalTorusBaseChange F K A.M.group U i hi.1 hi.2.1).mp hi
  have hj := (maximalTorusBaseChange F K A.M.group A.I.T.coinv A.H.i A.H.maximal.1
    A.H.maximal.2.1).mp A.H.maximal
  have hb := h.baseChange_toAlgebraicClosure
  have := hb.smooth
  have := hb.isAffineHom
  have := h.connectedSpace_toAlgebraicClosure
  obtain ⟨g,u,hu⟩ := maximalTorusConjugacy K (overClosure A.M.group) (geometric U)
    (geometric A.I.T.coinv) ((bc).map i) ((bc).map A.H.i) hi' hj
  refine ⟨u,geomEquiv A.M.group g,?_⟩
  rw [inner,MulEquiv.symm_apply_apply]
  exact hu

theorem at_conjugate (A : EllipticEndoscopy L) (j : U.toGrp ⟶ A.M.group)
    (u : geometric U ≅ geometric A.I.T.coinv) (y : Geom A.M.group)
    (h : (bc).map j ≫ (inner y).hom = CommGroupScheme.groupHom u.hom ≫ (bc).map A.H.i)
    (a : Geom U.toGrp) : onPoints j a = y⁻¹ * A.M.incl (points u a) * (y⁻¹)⁻¹ := by
  have h' := congrArg (fun f => atGeom f a) h
  simp only [WeylPoints.atGeom_comp',inner_apply,← WeylPoints.onPoints_eq_atGeom] at h'
  change y * onPoints j a * y⁻¹ = A.M.incl (points u a) at h'
  rw [← h']; group

theorem endoscopic_discrepancy (A : EllipticEndoscopy L) (i : U.toGrp ⟶ A.M.group)
    (w : Geom U.toGrp ≃* A.I.T.Target) (y : Geom A.M.group)
    (hy : ∀ a, onPoints i a = y * A.M.incl (w a) * y⁻¹) (σ : Gal F) :
    ∃ r ∈ A.I.T.weyl, ∀ a, r (σ • w a) = w (σ • a) := by
  let d : MulAut (Geom U.toGrp) := MulDistribMulAction.toMulAut _ _ σ
  let r : MulAut A.I.T.Target := (A.I.T.gal σ)⁻¹ |>.trans w.symm |>.trans d |>.trans w
  have hr (a : Geom U.toGrp) : r (σ • w a) = w (σ • a) := by
    change w (σ • w.symm (σ⁻¹ • σ • w a)) = _
    rw [inv_smul_smul,MulEquiv.symm_apply_apply]
  have hc := A.I.T.comparison A.orbits A.I.κ
  refine ⟨r,hc.2.1 ((hc.2.2 A.H _).mpr ⟨y⁻¹ * (σ • y),?_⟩),hr⟩
  intro b
  obtain ⟨a,rfl⟩ := MulAction.surjective σ b
  obtain ⟨x,rfl⟩ := w.surjective a
  change _ * A.M.incl _ * _ = A.M.incl (r (σ • w x))
  have he := onPoints_smul i σ x
  rw [hy,hy,smul_mul',smul_mul',smul_inv',← A.M.incl_smul] at he
  rw [hr,mul_inv_rev,inv_inv]
  calc
    _ = y⁻¹ * ((σ • y) * A.M.incl (σ • w x) * (σ • y)⁻¹) * y := by group
    _ = _ := by rw [← he]; group

end MarkedIndex

open MarkedIndex in
theorem markedFrameOfData (htw : AdmissibleWeylTwistStatement.{u}) (ht : TorusData L)
    (A : EllipticEndoscopy L) (i : U.toGrp ⟶ A.M.group) (hi : A.EllipticTorus i) :
    A.HasMarkedFrame i := by
  obtain ⟨u,y,hy⟩ := endoscopic_conjugate A i hi.1
  have hr := endoscopic_discrepancy A i (points u) y⁻¹ (at_conjugate A i u y hy)
  obtain ⟨x,hx,hw⟩ := htw A.I.T A.geometric U hi.1.1 u hr
  obtain ⟨T,B,hc⟩ := ambient_frame_of_data (S := A.I.T) ht x hx (fun σ => by
    obtain ⟨r,hr,_⟩ := hw σ
    exact ⟨r,hr⟩)
  obtain ⟨f,hf⟩ := comparison_iso hi.1.1 (ht.2 T) A.geometric u x hw B.e hc
  have he : (GroupScheme.baseChange (toAlgebraicClosure F)).map (f.hom ≫ i) ≫ (inner y).hom =
      CommGroupScheme.groupHom B.e.hom ≫
        (GroupScheme.baseChange (toAlgebraicClosure F)).map A.H.i := by
    rw [Functor.map_comp,Category.assoc,hy,← Category.assoc]
    exact congrArg (fun g => g ≫ (GroupScheme.baseChange (toAlgebraicClosure F)).map A.H.i) hf
  exact ⟨T,B,points B.e,f,fun _ => rfl,⟨_,hc⟩,
    pairs_iff A.M.reductive (f.hom ≫ i) A.H.i B.e (inner y) he,
    y⁻¹,at_conjugate A (f.hom ≫ i) B.e y he⟩

theorem markedFrameOfTwist : MarkedFrameOfTwistStatement.{u} := by
  intro htw ht F _ _ L A U i hi
  exact markedFrameOfData htw (MarkedIndex.torusData_of_pair ht) A i hi

end Langlands.Stabilization.TwistedElliptic
