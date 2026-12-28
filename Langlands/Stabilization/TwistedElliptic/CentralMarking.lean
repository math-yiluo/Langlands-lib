import Langlands.Stabilization.TwistedElliptic.GeometricTwist
import Langlands.Stabilization.TwistedElliptic.MarkedAmbient
import Langlands.Stabilization.TwistedElliptic.DiagramTransport

/-! # The ambient central intersection for norm markings -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme Elliptic Elliptic.GaloisTransfer Global Endoscopy.Data
  Endoscopy.Generic Endoscopy.Parameter Coefficient

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {W : Type u} [Group W] [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {b c : W → ComplexGL B.n} {U : EndoscopicDatum B b} {V : EndoscopicDatum B c}
  {A A' : EllipticEndoscopy L}
  (P : MatrixPairing A.E.torus A.M.group U) (Q : MatrixPairing A'.E.torus A'.M.group V)

/-- The ambient realizations induce conjugate embeddings for the second choice
of maximal torus, with the same parametrization. -/
def CompatibleEmbedding : Prop :=
  ∃ x ∈ B.dual, ∀ t, P.ambient.model.embed A'.E.torus.choice t =
    x * Q.fullMark t * x⁻¹

variable {P Q}

theorem CompatibleEmbedding.of_eq
    (h : P.ambient.model.embed A'.E.torus.choice = Q.fullMark) : P.CompatibleEmbedding Q :=
  ⟨1, one_mem _, fun t => by rw [h, one_mul, inv_one, mul_one]⟩

theorem AmbientMarking.normMark (h : P.AmbientMarking) : P.NormMark := by
  refine ⟨1, one_mem _, fun x => ?_⟩
  rw [one_mul, inv_one, mul_one]
  have he : P.mark = P.fullMark.comp A.E.torus.dualNorm := MonoidHom.ext h.norm
  rw [he]

/-- Test a central element using any preimage under the full torus embedding. -/
theorem NormMark.mem_of_embedding (h : P.NormMark) (z : center B.toMatrixLGroup)
    (t : TorusDualPoints A.E.torus.choice) (ht : P.fullMark t = z.val) :
    z.val ∈ U.dual ↔ t ∈ A.E.torus.dualNorm.range := by
  obtain ⟨q,hq,he⟩ := h
  have hc : q * z.val = z.val * q := Subgroup.mem_centralizer_iff.mp z.property.2 q hq
  rw [P.central_mem_mark, he, hc, mul_inv_cancel_right]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w, (P.ambient.model.isDual A.E.torus.choice).1 (hw.trans ht.symm)⟩
  · rintro ⟨w,hw⟩
    exact ⟨w, (congrArg P.fullMark hw).trans ht⟩

/-- The two norm markings cut out the same subgroup of the ambient center,
even for different cocycles. -/
theorem NormMark.central_iff (h : P.NormMark) (h' : Q.NormMark)
    (agree : P.CompatibleEmbedding Q) (z : center B.toMatrixLGroup) :
    z.val ∈ U.dual ↔ z.val ∈ V.dual := by
  obtain ⟨e⟩ := A.E.torus.nonempty_twistComparison A'.E.torus
  have he := P.ambient.model.compare A.E.torus.choice A'.E.torus.choice e.iso
  rw [P.ambient.dual_eq] at he
  obtain ⟨x,hx,hxe⟩ := he.mp e.conjugate
  obtain ⟨y,hy,hye⟩ := agree
  let t := liftChar A'.E.torus.choice (Q.ambientCentre.eval z)
  have ht : Q.fullMark t = z.val :=
    Q.ambient.embed_eval L.quasiSplit.isConnectedReductive A'.E.torus.choice z
  have hc (g) (hg : g ∈ B.dual) : g * z.val * g⁻¹ = z.val := by
    rw [Subgroup.mem_centralizer_iff.mp z.property.2 g hg, mul_inv_cancel_right]
  have hu : P.fullMark (dualPullback A.E.torus.choice A'.E.torus.choice e.iso.hom t) = z.val := by
    exact (hxe t).symm.trans (by rw [hye, ht, hc y hy, hc x hx])
  rw [h.mem_of_embedding z _ hu, h'.mem_of_embedding z t ht]
  exact e.mem_dualNorm_iff P.matrixTwist.twist_finite Q.matrixTwist.twist_finite t

/-- Reuse the same restriction, resolution and intermediate group for the
second datum. Only the two component terms change. -/
def NormMark.transportIndices (h : P.NormMark) (h' : Q.NormMark)
    (agree : P.CompatibleEmbedding Q)
    (hB : B.toMatrixLGroup.IsReductiveModel) (hU : HasDiagonalCartan U.dual)
    (hV : HasDiagonalCartan V.dual)
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {hG : IsConnectedReductive G}
    {p : EllipticPoint hG θ} {R : Kappa.Resolution p} {T : Type*} [AddGroup T]
    (J : RestrictionIndices p R U T) : RestrictionIndices p R V T :=
  J.transport (CentralDifference.componentEquiv P.globalData Q.globalData hB hU hV
    (h.central_iff h' agree)) (Equiv.cast (congrArg
      (fun H : Subgroup (ComplexGL B.n) => CentralComponents H)
      (CentralDifference.overlap_eq (h.central_iff h' agree))))

theorem NormMark.transportDiagram (h : P.NormMark) (h' : Q.NormMark)
    (agree : P.CompatibleEmbedding Q)
    (hB : B.toMatrixLGroup.IsReductiveModel) (hU : HasDiagonalCartan U.dual)
    (hV : HasDiagonalCartan V.dual)
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {hG : IsConnectedReductive G}
    (hd : HasDiagram hG θ U) : HasDiagram hG θ V :=
  CentralDifference.transportDiagram P.globalData Q.globalData hB hU hV
    (h.central_iff h' agree) hd

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
