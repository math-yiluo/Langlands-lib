import Langlands.Stabilization.TwistedElliptic.MarkedRealization
import Langlands.Stabilization.TwistedElliptic.MarkedFactor

/-! # Recovery of the source datum from the marked class -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme GeometricRoot Elliptic Elliptic.DualRealization TorusDual
  Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Coefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3500

open private ratio_mark from Langlands.Stabilization.TwistedElliptic.MarkedWeil
open private lift_iff equivalence_of_lifts from Langlands.Stabilization.TwistedElliptic.MarkedBoundary

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {W : Type*} [Group W] [TopologicalSpace W]
  {A A' : EllipticEndoscopy L} {B : TwistedMatrixLGroup W} {b : W → ComplexGL B.n}
  {U V : EndoscopicDatum B b}
  {P : MatrixPairing A.E.torus A.M.group U} {Q : MatrixPairing A'.E.torus A'.M.group V}
  {e : A.Mark ≅ A'.Mark}
  {z : cycles Q.projection (A'.E.torus.R.r ≫ A'.E.torus.R.v)}
  {M : FullLift Q.projection A'.E.torus z}

namespace LiftRealization

variable (R : P.LiftRealization Q M e)

/-- Conjugation transports the source connected centralizer into the new one. -/
theorem conj_dual {y : ComplexGL B.n} (hy : y ∈ U.dual) :
    R.x * y * R.x⁻¹ ∈ Q.translatedH M := by
  have hc : IsPreconnected (U.dual : Set (ComplexGL B.n)) := by
    change IsPreconnected {g | MonoidHom.inl (ComplexGL B.n) W g ∈ U.group}
    rw [U.dual_eq]
    exact isPreconnected_connectedComponentIn
  let k := fun g => R.x * g * R.x⁻¹
  have hk : Continuous k := (continuous_const.mul continuous_id).mul continuous_const
  change k y ∈ (Q.translatedH M : Set _)
  rw [translatedH, Delta.neutral_eq]
  refine (hc.image k hk.continuousOn).subset_connectedComponentIn
    ⟨1,U.dual.one_mem,by simp [k]⟩ ?_ (Set.mem_image_of_mem _ hy)
  rintro _ ⟨a,ha,rfl⟩
  have hd : k a ∈ B.dual := B.dual.mul_mem
    (B.dual.mul_mem R.mem (U.le ha)) (B.dual.inv_mem R.mem)
  refine ⟨hd,Subgroup.mem_centralizer_iff.mpr ?_⟩
  rintro _ rfl
  obtain ⟨c,hc,he⟩ := R.twist
  have hcomm : k a * c = c * k a := Subgroup.mem_centralizer_iff.mp hc.2 _ hd
  apply mul_left_cancel (a := c)
  calc
    _ = R.x * (U.s * a) * R.x⁻¹ := by rw [← mul_assoc,← he]; dsimp [k]; group
    _ = k a * (c * Q.translatedS M) := by rw [U.commute_s_of_mem_dual ha,← he]; dsimp [k]; group
    _ = _ := by rw [← mul_assoc,hcomm,mul_assoc]

/-- For some lift in the source the discrepancy belongs even to the marked torus. -/
theorem exists_marked (hQ : Q.AmbientMarking) (w : W) :
    ∃ g, (g,w) ∈ U.group ∧ R.x * g * R.x⁻¹ * (Q.translatedWeil M w)⁻¹ ∈ Q.mark.range := by
  obtain ⟨g,h,hg,hh,ha,hu⟩ := R.weil w
  have ht := ratio_mark Q hQ hh (Q.normalLift_spec w).1 ha (Q.full_action hQ (Q.normalLift_spec w))
  have hk : Q.fullMark (M.u w) ∈ B.dual ⊓ Subgroup.centralizer (Q.mark.range : Set _) := by
    rw [hQ.centralizer]
    exact ⟨_,rfl⟩
  have he := Subgroup.mem_centralizer_iff.mp hk.2 _ ht
  refine ⟨g,hg,?_⟩
  have e : R.x * g * R.x⁻¹ = Q.fullMark (M.u w) * h := by rw [hu,inv_mul_cancel_right]
  rw [e,translatedWeil,mul_inv_rev,← mul_assoc, mul_assoc (Q.fullMark (M.u w)),← he,
    mul_inv_cancel_right]
  exact ht

theorem correct (hQ : Q.AmbientMarking) {w : W} {a : ComplexGL B.n} (ha : (a,w) ∈ U.group) :
    R.x * a * R.x⁻¹ * (Q.translatedWeil M w)⁻¹ ∈ Q.translatedH M := by
  obtain ⟨g,hg,ht⟩ := R.exists_marked hQ w
  have hy := R.conj_dual ((lift_iff hg a).mp ha)
  have h := (Q.translatedH M).mul_mem hy (Q.mark_le_translatedH M hQ ht)
  convert h using 1
  group

/-- A continuous splitting obtained by conjugating any chosen source splitting. -/
def sectionOfRealization (hQ : Q.AmbientMarking) : Q.TranslationSection M where
  c := {
    toMonoidHom := (MulAut.conj R.x).toMonoidHom.comp (MatrixSection.ofDatum U).c.toMonoidHom
    continuous_toFun := (continuous_const.mul (MatrixSection.ofDatum U).c.continuous).mul continuous_const }
  correct w := by
    apply R.correct hQ
    have h := (MatrixSection.ofDatum U).lift_mem w
    rw [show (MatrixSection.ofDatum U).extension = U.group from
      MatrixSection.extension_ofSplitting U _ _ _] at h
    exact h

theorem isEquivalence (hQ : Q.AmbientMarking)
    (hb : Cohomologous B.toMatrixLGroup b (Q.translatedCocycle M)) (D : Q.TranslationSection M) :
    U.IsEquivalence (Q.translatedDatum M hQ hb D) R.x := by
  refine equivalence_of_lifts R.mem R.twist (fun w => ?_)
  obtain ⟨g,hg,ht⟩ := R.exists_marked hQ w
  exact ⟨g,hg,(Q.mem_translatedDatum M hQ hb D _).mpr (Q.mark_le_translatedH M hQ ht)⟩

end LiftRealization

variable (P Q M)

/-- An aligned equivalence identifies the uncorrected Weil lifts with differences. -/
def realizationOfEquivalence (hQ : Q.AmbientMarking)
    (hb : Cohomologous B.toMatrixLGroup b (Q.translatedCocycle M)) (D : Q.TranslationSection M)
    {x : ComplexGL B.n} (hx : U.IsEquivalence (Q.translatedDatum M hQ hb D) x)
    (ha : P.Aligns Q e x) : P.LiftRealization Q M e where
  x := x
  mem := hx.1
  aligns := ha
  twist := hx.2.2
  weil w := by
    have hy : (Q.translatedWeil M w,w) ∈ (Q.translatedDatum M hQ hb D).group := by
      rw [Q.mem_translatedDatum]
      change Q.translatedWeil M w * (Q.translatedWeil M w)⁻¹ ∈ Q.translatedH M
      rw [mul_inv_cancel]
      exact (Q.translatedH M).one_mem
    rw [← hx.2.1, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv ConjAct.toConjAct,
      ConjAct.toConjAct_smul] at hy
    simp only [MonoidHom.inl_apply,Prod.mul_def,Prod.fst_inv,Prod.snd_inv,inv_inv,inv_one,
      one_mul,mul_one] at hy
    refine ⟨_,Q.normalLift w,hy,(Q.normalLift_spec w).1,Q.full_action hQ (Q.normalLift_spec w),?_⟩
    rw [translatedWeil]
    group

variable [IsTopologicalGroup W] [BaireSpace W]

/-- A full lift represents the marked class exactly when the translation splits,
retains the prescribed central parameter, and recovers the source at this marking. -/
theorem markedClass_eq_iff_translatedDatum (hP : P.AmbientMarking) (hQ : Q.AmbientMarking)
    (agree : P.ambient.model.embed A'.E.torus.choice = Q.fullMark)
    (hp : P.projection = Q.projection) {C : A.I.Space ≃ₜ* A'.I.Space}
    (hc : A.I.Transports A'.I (markPoints e) C) :
    P.markedClass Q hP hQ agree hp hc = classOf Q.projection (A'.E.torus.R.r ≫ A'.E.torus.R.v) z ↔
      ∃ (hb : Cohomologous B.toMatrixLGroup b (Q.translatedCocycle M))
        (D : Q.TranslationSection M) (x : ComplexGL B.n),
        U.IsEquivalence (Q.translatedDatum M hQ hb D) x ∧ P.Aligns Q e x := by
  constructor
  · intro he
    obtain ⟨R⟩ := (P.markedClass_eq_iff_realization Q M hP hQ agree hp hc).mp he
    have hb := (Q.translatedCocycle_class_iff M).mpr
      (he ▸ P.ambientClass_markedClass Q hP hQ agree hp hc)
    let D := R.sectionOfRealization hQ
    exact ⟨hb,D,R.x,R.isEquivalence hQ hb D,R.aligns⟩
  · rintro ⟨hb,D,x,hx,ha⟩
    exact (P.markedClass_eq_iff_realization Q M hP hQ agree hp hc).mpr
      ⟨P.realizationOfEquivalence Q M hQ hb D hx ha⟩

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
