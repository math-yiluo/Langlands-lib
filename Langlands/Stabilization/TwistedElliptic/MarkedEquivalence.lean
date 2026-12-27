import Langlands.Stabilization.TwistedElliptic.MarkedCartan
import Langlands.Stabilization.TwistedElliptic.MatrixMark
import Langlands.Stabilization.Elliptic.DualRealization.Transport

/-! # Equivalence of matrix data tested at a geometric marking -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme TorusResolution GeometricRoot WeylPoints Elliptic.DualRealization
  Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {W : Type u} [Group W] [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {b : W → ComplexGL B.n} {U V : EndoscopicDatum B b}
  {A A' : EllipticEndoscopy L} (P : MatrixPairing A.E.torus A.M.group U)
  (Q : MatrixPairing A'.E.torus A'.M.group V)

/-- Compare the two twisted elements and the differences of lifts of each
Weil element in the two sections, keeping track of the marking. -/
def SectionMatch (e : A.Mark ≅ A'.Mark) : Prop :=
  ∃ x ∈ B.dual, P.Aligns Q e x ∧
    (∃ z ∈ center B.toMatrixLGroup, x * U.s * x⁻¹ = z * V.s) ∧
    ∀ w, x⁻¹ * (MatrixSection.ofDatum V).c w * x * ((MatrixSection.ofDatum U).c w)⁻¹ ∈ U.dual

theorem sectionMatch_iff (e : A.Mark ≅ A'.Mark) :
    P.SectionMatch Q e ↔ ∃ x, U.IsEquivalence V x ∧ P.Aligns Q e x := by
  have ext (D : EndoscopicDatum B b) : (MatrixSection.ofDatum D).extension = D.group :=
    MatrixSection.extension_ofSplitting D _ _ _
  have hH : (MatrixSection.ofDatum U).H = U.dual :=
    SetLike.coe_injective ((MatrixSection.ofDatum U).H_eq.trans U.dual_eq.symm)
  have iff_ext (x : ComplexGL B.n) (hx : x ∈ B.dual)
      (hz : ∃ z ∈ center B.toMatrixLGroup, x * U.s * x⁻¹ = z * V.s) :
      (ConjAct.toConjAct (MonoidHom.inl (ComplexGL B.n) W x) • U.group = V.group) ↔
      ∀ w, x⁻¹ * (MatrixSection.ofDatum V).c w * x * ((MatrixSection.ofDatum U).c w)⁻¹ ∈ U.dual := by
    have h : (MatrixSection.ofDatum U).Conjugates (MatrixSection.ofDatum V) x := ⟨hx,hz⟩
    have he := h.extension_iff
    rw [ext, ext, hH] at he
    exact he
  constructor
  · rintro ⟨x,hx,he,hz,hw⟩
    exact ⟨x,⟨hx,(iff_ext x hx hz).mpr hw,hz⟩,he⟩
  · rintro ⟨x,⟨hx,hg,hz⟩,he⟩
    exact ⟨x,hx,he,hz,(iff_ext x hx hz).mp hg⟩

private theorem adjust_equivalence {x y : ComplexGL B.n} (hx : U.IsEquivalence V x)
    (hy : y ∈ V.dual) : U.IsEquivalence V (y * x) := by
  obtain ⟨hx,hg,z,hz,hs⟩ := hx
  have ha := V.dual_le_aut hy
  refine ⟨B.dual.mul_mem ha.1 hx, ?_, z, hz, ?_⟩
  · rw [map_mul, map_mul, mul_smul, hg, ha.2.1]
  · have hzy : y * z = z * y := Subgroup.mem_centralizer_iff.mp hz.2 _ ha.1
    calc y * x * U.s * (y * x)⁻¹ = y * (x * U.s * x⁻¹) * y⁻¹ := by group
      _ = z * V.s := by
        rw [hs, ← mul_assoc, hzy, mul_assoc z y, ← V.commute_s_of_mem_dual hy,
          mul_assoc z, mul_inv_cancel_right]

/-- The section test recovers the unmarked equivalence relation for a fixed
ambient cocycle, allowing the isomorphism of geometric tori to vary. -/
theorem equivalent_iff_sectionMatch : U.Equivalent V ↔ ∃ e, P.SectionMatch Q e := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy,e,he⟩ := P.adjust Q x (fun g => mem_conj_iff hx.2.1 g 1)
    exact ⟨e,(P.sectionMatch_iff Q e).mpr ⟨_, adjust_equivalence hx hy, he⟩⟩
  · rintro ⟨e,he⟩
    obtain ⟨x,hx,_⟩ := (P.sectionMatch_iff Q e).mp he
    exact ⟨x,hx⟩

/-- The covariant map of geometric points of the marked quotient tori. -/
def markPoints {S T : CommGroupScheme (Spec (CommRingCat.of F))}
    (e : geometric S ≅ geometric T) : Geom S.toGrp ≃* Geom T.toGrp where
  toFun := atGeom (CommGroupScheme.groupHom e.hom)
  invFun := atGeom (CommGroupScheme.groupHom e.inv)
  left_inv a := by
    rw [← WeylPoints.atGeom_comp']
    change atGeom (CommGroupScheme.groupHom (e.hom ≫ e.inv)) a = a
    rw [e.hom_inv_id, GeometricRoot.atGeom_id]
  right_inv a := by
    rw [← WeylPoints.atGeom_comp']
    change atGeom (CommGroupScheme.groupHom (e.inv ≫ e.hom)) a = a
    rw [e.inv_hom_id, GeometricRoot.atGeom_id]
  map_mul' a b := by simp [atGeom, map_mul]

theorem points_of_carries {w : A.I.TorusMap A'.I} (h : A.Carries A' w) :
    ∃ e : A.Mark ≅ A'.Mark, markPoints e = w := by
  obtain ⟨_,hC,_⟩ := h
  obtain ⟨e,he,_⟩ := hC.1.2.1
  exact ⟨e,MulEquiv.ext he⟩

theorem equivalent_iff_points : A.Equivalent A' ↔ ∃ e : A.Mark ≅ A'.Mark, A.Carries A' (markPoints e) := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨e,rfl⟩ := points_of_carries hw
    exact ⟨e,hw⟩
  · rintro ⟨e,he⟩
    exact ⟨_,he⟩

/-- The remaining comparison at a specified geometric marking. -/
def CharacterComparison : Prop :=
  ∀ e : A.Mark ≅ A'.Mark, A.Carries A' (markPoints e) ↔ P.SectionMatch Q e

theorem equivalent (h : P.CharacterComparison Q) : A.Equivalent A' ↔ U.Equivalent V := by
  rw [equivalent_iff_points, P.equivalent_iff_sectionMatch Q]
  exact exists_congr h

theorem transports (h : P.CharacterComparison P) : P.Transports where
  forward w hw := by
    obtain ⟨e,rfl⟩ := points_of_carries hw
    obtain ⟨x,hx,he⟩ := (P.sectionMatch_iff P e).mp ((h e).mp hw)
    exact ⟨x,hx,e.symm,rfl,(P.aligns_iff P e x).mp he⟩
  backward x hx hn := by
    obtain ⟨e,he⟩ := (P.aligns_iff_range P x).mpr (Subgroup.mem_normalizer_iff.mp hn)
    exact ⟨markPoints e,(h e).mpr ((P.sectionMatch_iff P e).mpr ⟨x,hx,he⟩),
      e.symm,rfl,(P.aligns_iff P e x).mp he⟩

theorem outerIndex (h : P.CharacterComparison P) : A.outerIndex = Nat.card U.Out :=
  P.outerIndex_eq P.cartan (P.transports h)

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
