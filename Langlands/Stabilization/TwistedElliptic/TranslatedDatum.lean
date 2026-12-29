import Langlands.Stabilization.TwistedElliptic.MarkedTranslate
import Langlands.Stabilization.TwistedElliptic.MatrixClasses

/-! # The endoscopic datum of a split translation -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GeometricRoot Elliptic Elliptic.DualRealization TorusDual
  Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Coefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

variable {F : Type} [Field F] {L : QuasiSplitChart F}
  {W : Type*} [Group W] [TopologicalSpace W]

/-- The trivial total cocycle with trivial lifts. -/
def TorusDual.unitLift (p : W →* Gal(AlgebraicClosure F/F)) (T : EndoscopicTorus L) :
    FullLift p T 1 where
  d := 1
  u _ := 1
  vertex := by
    change pull T.R.r 1 = (1 : Points T.R.Tsc)⁻¹
    rw [map_one]
    exact (@inv_one (Points T.R.Tsc) _).symm
  weil _ := map_one _

namespace MatrixPairing

open private symm from Langlands.Stabilization.TwistedElliptic.MatrixClasses
open private closed_ambient from Langlands.Stabilization.TwistedElliptic.MarkedContinuity

variable [NumberField F] {A : EllipticEndoscopy L} {B : TwistedMatrixLGroup W}
  {b b' : W → ComplexGL B.n} {U : EndoscopicDatum B b}
  (P : MatrixPairing A.E.torus A.M.group U)
  {z z' : cycles P.projection (A.E.torus.R.r ≫ A.E.torus.R.v)}
  (M : FullLift P.projection A.E.torus z) (N : FullLift P.projection A.E.torus z')

private theorem translated_left (w : W) : P.translatedCocycle M w =
    U.cocycle w * P.ambient.matrixFactor (B := B.toMatrixLGroup) A.E.torus M w :=
  Subgroup.mem_centralizer_iff.mp (U.isCocycle.2.1 w).2 _
    ((P.ambient.isCocycle_matrixFactor (B := B.toMatrixLGroup) A.E.torus M P.continuous).2.1 w).1

theorem translatedCocycle_compare :
    Cohomologous B.toMatrixLGroup (P.translatedCocycle M) (P.translatedCocycle N) ↔
      ambientClass P.projection A.E.torus (classOf P.projection (A.E.torus.R.r ≫ A.E.torus.R.v) z) =
      ambientClass P.projection A.E.torus (classOf P.projection (A.E.torus.R.r ≫ A.E.torus.R.v) z') := by
  rw [← P.ambient.cohomologous_matrixFactor_iff (B := B.toMatrixLGroup) A.E.torus M N P.continuous
    (fun w => ⟨P.normalLift w,U.le (P.normalLift_spec w).1⟩)]
  constructor
  · rintro ⟨t,ht,he⟩
    refine ⟨t,ht,fun x hx => ?_⟩
    have h := he x hx
    rw [P.translated_left, P.translated_left, mul_assoc] at h
    exact mul_left_cancel h
  · rintro ⟨t,ht,he⟩
    refine ⟨t,ht,fun x hx => ?_⟩
    rw [P.translated_left, P.translated_left, mul_assoc, he x hx]

theorem translatedCocycle_unit :
    P.translatedCocycle (unitLift P.projection A.E.torus) = U.cocycle := by
  funext w
  let T := A.E.torus
  have he : (unitLift P.projection T).factor w = 1 := by
    change (1 : Points T.R.T) * (action T.R.T (P.projection w) 1)⁻¹ * (pull T.R.v 1)⁻¹ = 1
    rw [map_one, map_one, mul_inv_cancel (1 : Points T.R.T)]
    exact mul_inv_cancel (1 : Points T.R.T)
  unfold translatedCocycle MatrixRealization.matrixFactor
  rw [he,map_one,one_mul]

/-- Restriction to the ambient complex detects whether the translation
preserves the original parameter. -/
theorem translatedCocycle_class_iff : Cohomologous B.toMatrixLGroup b (P.translatedCocycle M) ↔
    ambientClass P.projection A.E.torus (classOf P.projection (A.E.torus.R.r ≫ A.E.torus.R.v) z) = 1 := by
  have e := P.translatedCocycle_compare (unitLift P.projection A.E.torus) M
  rw [P.translatedCocycle_unit, map_one, map_one, eq_comm] at e
  rw [← e]
  exact ⟨MatrixClasses.trans (symm U.cohomologous), MatrixClasses.trans U.cohomologous⟩

/-- Continuous homomorphic choices in the cosets of the form `H' * g'_w`. -/
structure TranslationSection where
  c : W →ₜ* ComplexGL B.n
  correct : ∀ w, c w * (P.translatedWeil M w)⁻¹ ∈ P.translatedH M

theorem translatedH_le {y : ComplexGL B.n} (hy : y ∈ P.translatedH M) :
    y ∈ B.dual ∧ P.translatedS M * y = y * P.translatedS M := by
  obtain ⟨h,k⟩ := Delta.neutral_le _ hy
  exact ⟨h,Subgroup.mem_centralizer_iff.mp k _ rfl⟩

variable (hP : P.AmbientMarking) (hc : Cohomologous B.toMatrixLGroup b' (P.translatedCocycle M))
  (C : P.TranslationSection M)

/-- Presentation by the corrected section, with the computed central cocycle. -/
def translatedSection (hP : P.AmbientMarking)
    (hc : Cohomologous B.toMatrixLGroup b' (P.translatedCocycle M))
    (C : P.TranslationSection M) : MatrixSection B b' where
  s := P.translatedS M
  s_mem := P.translatedS_mem M
  semisimple := P.translatedS_semisimple M hP
  c := C.c
  lifts w := by
    have h : (C.c w * (P.translatedWeil M w)⁻¹,(1 : W)) ∈ B.group :=
      (P.translatedH_le M (C.correct w)).1
    simpa only [Prod.mk_mul_mk,inv_mul_cancel_right,one_mul] using
      B.group.mul_mem h (P.translatedWeil_mem M w)
  cocycle := P.translatedCocycle M
  crossed := P.translatedCocycle_crossed M
  class_eq := hc
  intertwines w := by
    let y := C.c w * (P.translatedWeil M w)⁻¹
    obtain ⟨hy,he⟩ := P.translatedH_le M (C.correct w)
    have ha : y * P.translatedCocycle M w = P.translatedCocycle M w * y :=
      Subgroup.mem_centralizer_iff.mp ((P.translatedCocycle_crossed M).2.1 w).2 _ hy
    change P.translatedS M * y = y * P.translatedS M at he
    have e : C.c w = y * P.translatedWeil M w := (inv_mul_cancel_right _ _).symm
    rw [e,← mul_assoc,he,mul_assoc y,P.translated_intertwines M hP,← mul_assoc,
      ← mul_assoc,ha,mul_assoc (P.translatedCocycle M w) y]

/-- The matrix datum with the translated twist and the prescribed central class. -/
def translatedDatum (hP : P.AmbientMarking)
    (hc : Cohomologous B.toMatrixLGroup b' (P.translatedCocycle M))
    (C : P.TranslationSection M) : EndoscopicDatum B b' :=
  (P.translatedSection M hP hc C).datum (closed_ambient P)

theorem mem_translatedDatum (x : ComplexGL B.n × W) :
    x ∈ (P.translatedDatum M hP hc C).group ↔ x.1 * (P.translatedWeil M x.2)⁻¹ ∈ P.translatedH M := by
  change x.1 * (C.c x.2)⁻¹ ∈ P.translatedH M ↔ _
  rw [← (P.translatedH M).mul_mem_cancel_right (C.correct x.2)]
  rw [mul_assoc, inv_mul_cancel_left]

theorem translatedDatum_independent (D : P.TranslationSection M) :
    P.translatedDatum M hP hc C = P.translatedDatum M hP hc D := by
  have he : (P.translatedSection M hP hc C).extension = (P.translatedSection M hP hc D).extension := by
    ext x
    exact (P.mem_translatedDatum M hP hc C x).trans (P.mem_translatedDatum M hP hc D x).symm
  unfold translatedDatum MatrixSection.datum
  simp only [he]
  rfl

end MatrixPairing
end Langlands.Stabilization.TwistedElliptic
