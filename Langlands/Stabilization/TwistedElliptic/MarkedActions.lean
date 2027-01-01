import Langlands.Stabilization.TwistedElliptic.CharacterOuter
import Langlands.Stabilization.TwistedElliptic.EndoscopicTransportProof

/-! # Geometric actions of matrix normalizers -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj NumberField Pointwise

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme AlgebraicFundamentalGroup GeometricRoot Elliptic Elliptic.DualRealization
  Elliptic.AdelicLocalization Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter
  ClassFieldTheory.Global TorusDual TorusClass Coefficient StandardModel
open Elliptic.GlobalTateNakayama TorusClass.AtLevel
open _root_.Langlands.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

open NormalizerEnumeration WeylPoints
open private dual_ext from Langlands.Stabilization.TwistedElliptic.MarkedAmbient

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {A : EllipticEndoscopy L} {W : Type*} [Group W] [TopologicalSpace W]
  {B : TwistedMatrixLGroup W} {b : W → ComplexGL B.n} {U : EndoscopicDatum B b}
  {P : MatrixPairing A.E.torus A.M.group U}
  {w v : MulAut A.I.T.Target} {x y : ComplexGL B.n}

local notation "N" => Subgroup.normalizer (P.mark.range : Set (ComplexGL B.n))
local notation "Z" => Subgroup.centralizer (P.mark.range : Set (ComplexGL B.n))

theorem Paired.normalizes (h : P.Paired w x) : x ∈ N := by
  obtain ⟨e,_,he⟩ := h
  exact Subgroup.mem_normalizer_iff.mpr ((P.aligns_iff_range P x).mp
    ⟨e.symm,(P.aligns_iff P e.symm x).mpr he⟩)

theorem exists_paired_iff : (∃ w, P.Paired w x) ↔ x ∈ N := by
  refine ⟨fun ⟨_,h⟩ => h.normalizes,fun hn => ?_⟩
  obtain ⟨e,he⟩ := (P.aligns_iff_range P x).mpr (Subgroup.mem_normalizer_iff.mp hn)
  exact ⟨_,e.symm,rfl,(P.aligns_iff P e x).mp he⟩

/-- Triviality on geometric points detects the pointwise centralizer on the dual side. -/
theorem Paired.one_iff (h : P.Paired w x) : w = 1 ↔ x ∈ Z := by
  obtain ⟨e,rfl,he⟩ := h
  have hi : torusMulAut e.symm = 1 ↔ e.hom = 𝟙 A.Mark := by
    constructor
    · intro h
      have h' : torusMulAut e = 1 := inv_eq_one.mp h
      exact hom_ext_atGeom A.I.T.isSplitTorus_coinv A.I.T.isSplitTorus_coinv
        (fun a => (DFunLike.congr_fun h' a).trans (GeometricRoot.atGeom_id a).symm)
    · intro h
      have hr : e = Iso.refl A.Mark := Iso.ext h
      rw [hr]
      exact torusMulAut_refl
  rw [hi]
  constructor
  · intro h
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨z,rfl⟩
    have hz := he z
    rw [h] at hz
    exact (mul_inv_eq_iff_eq_mul.mp (hz.trans
      (congrArg P.mark (dualPullback_id A.markedChoice z)))).symm
  · intro h
    apply dual_ext A.markedChoice A.markedChoice
    intro z
    apply (P.target.model.isDual A.markedChoice).1
    refine Eq.trans (he z).symm ?_
    have hz := Subgroup.mem_centralizer_iff.mp h _ (show P.mark z ∈ P.mark.range from ⟨z,rfl⟩)
    rw [← hz, mul_inv_cancel_right]
    exact (congrArg P.mark (dualPullback_id A.markedChoice z)).symm

theorem Paired.eq_iff (hx : P.Paired w x) (hy : P.Paired v y) :
    w = v ↔ x⁻¹ * y ∈ Z := by
  rw [← (hx.inv.mul hy).one_iff, inv_mul_eq_one]

theorem Paired.eq_iff_coset (hP : P.AmbientMarking) (hx : P.Paired w x) (hy : P.Paired v y)
    (hx' : x ∈ B.dual) (hy' : y ∈ B.dual) :
    w = v ↔ coset P.fullMark.range x = coset P.fullMark.range y := by
  rw [hx.eq_iff hy,same,← hP.centralizer,Subgroup.mem_inf]
  exact (and_iff_right (B.dual.mul_mem (B.dual.inv_mem hx') hy')).symm

variable (P)

/-- Match geometric actions with the cosets of any family of matrices where
coset equality detects the pointwise centralizer of the marking. -/
def pairedCosetsEquiv (R : Set (MulAut A.I.T.Target)) (X : Set (ComplexGL B.n))
    (T : Subgroup (ComplexGL B.n))
    (hr : ∀ w, w ∈ R ↔ ∃ x ∈ X, P.Paired w x)
    (ht : ∀ x ∈ X, ∀ y ∈ X, x⁻¹ * y ∈ T ↔ x⁻¹ * y ∈ Z) :
    R ≃ {q : Set (ComplexGL B.n) | ∃ x ∈ X, x ∈ N ∧ coset T x = q} := by
  classical
  choose a ha hp using fun w : R => (hr w.val).mp w.property
  refine Equiv.ofBijective (fun w => ⟨coset T (a w),a w,ha w,(hp w).normalizes,rfl⟩) ⟨?_,?_⟩
  · intro u v he
    have he' : coset T (a u) = coset T (a v) := congrArg Subtype.val he
    exact Subtype.ext (((hp u).eq_iff (hp v)).mpr ((ht _ (ha u) _ (ha v)).mp (same.mp he')))
  · rintro ⟨_,x,hx,hn,rfl⟩
    obtain ⟨w,hw⟩ := exists_paired_iff.mpr hn
    let u : R := ⟨w,(hr w).mpr ⟨x,hx,hw⟩⟩
    exact ⟨u,Subtype.ext (same.mpr ((ht _ (ha u) _ hx).mpr (((hp u).eq_iff hw).mp rfl)))⟩

/-- The endoscopic Weyl group agrees with the Weyl cosets of the marked dual torus. -/
def weylClassesEquiv : A.I.Weyl ≃ classes U.dual P.mark.range := by
  refine P.pairedCosetsEquiv A.I.Weyl U.dual P.mark.range ?_ ?_
  · intro w
    constructor
    · intro hw
      obtain ⟨e,rfl⟩ := points_of_carries (A.carries_weyl endoscopicTransport w hw)
      obtain ⟨x,hx,he⟩ := (P.weyl_iff e.symm).mp hw
      exact ⟨x,hx,e.symm,rfl,he⟩
    · rintro ⟨x,hx,e,rfl,he⟩
      exact (P.weyl_iff e).mpr ⟨x,hx,he⟩
  · intro x hx y hy
    have hc := (P.target.model.isDual A.markedChoice).2.2.2.1
    rw [P.target.dual_eq] at hc
    conv_lhs => rw [← hc,Subgroup.mem_inf]
    exact and_iff_right (U.dual.mul_mem (U.dual.inv_mem hx) hy)

/-- For a pairing realizing self-transports both ways, the geometric automorphisms
are exactly the ambient Weyl cosets of the marked matrix automorphisms. -/
def autClassesEquiv (hP : P.AmbientMarking) (h : P.Transports) : A.Aut ≃ P.autCosets U := by
  have hs : P.autCosets U = {q | ∃ x ∈ U.aut, x ∈ N ∧ coset P.fullMark.range x = q} := by
    ext q
    exact ⟨fun ⟨x,hn,hx,e⟩ => ⟨x,hx,hn,e⟩,fun ⟨x,hx,hn,e⟩ => ⟨x,hn,hx,e⟩⟩
  rw [hs]
  refine P.pairedCosetsEquiv A.Aut U.aut P.fullMark.range ?_ ?_
  · intro w
    change w ∈ A.Aut ↔ _
    rw [A.mem_aut endoscopicTransport]
    refine ⟨h.forward w,?_⟩
    rintro ⟨x,hx,hw⟩
    obtain ⟨v,hv,hv'⟩ := h.backward x hx hw.normalizes
    have he : w = v := (hw.eq_iff_coset hP hv' hx.1 hx.1).mpr rfl
    exact he.symm ▸ hv
  · intro x hx y hy
    rw [← hP.centralizer,Subgroup.mem_inf]
    exact and_iff_right (B.dual.mul_mem (B.dual.inv_mem hx.1) hy.1)

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
