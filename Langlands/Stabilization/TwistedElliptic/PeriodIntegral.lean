import Langlands.Stabilization.TwistedElliptic.PeriodIntersection

/-! # Integral tests for the character part of the period diagram -/

noncomputable section

open CategoryTheory AlgebraicGeometry Representation
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme TorusClass Elliptic PeriodSpace Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic
  Coefficient RelativeCentre SplitExponential

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

attribute [local instance] SplitExponential.free SplitExponential.finite EndoscopicTorus.freeV

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}

namespace EndoscopicTorus

variable (T : EndoscopicTorus L)

/-- An integral functional on the maximal torus cocharacters, modulo the
periods pulled back from the quotient torus. -/
def integralClass : Module.Dual ℤ (Adelic.X T.R.T) →ₗ[ℤ] T.Periods :=
  (project (cocharacterMap T.R.v).toLinearMap).comp (integral _)

omit [NumberField F] in
theorem integralClass_zero (χ : Module.Dual ℤ (Adelic.X T.R.T)) :
    T.integralClass χ = 0 ↔
      ∃ ψ : Module.Dual ℤ (Adelic.X T.R.V), ψ.comp (cocharacterMap T.R.v).toLinearMap = χ := by
  rw [integralClass, LinearMap.comp_apply, project_eq_zero]
  exact exists_congr fun _ => (integral_injective _).eq_iff

omit [NumberField F] in
theorem integralClass_fixed (χ : Module.Dual ℤ (Adelic.X T.R.T)) :
    T.integralClass χ ∈ T.fixedPeriods ↔
      ∀ σ, ∃ ψ : Module.Dual ℤ (Adelic.X T.R.V), ψ.comp (cocharacterMap T.R.v).toLinearMap =
        χ.comp (geometricAction F T.R.T σ) - χ := by
  refine (PeriodSpace.mem_fixed (cocharacterMap T.R.v) _).trans ?_
  apply forall_congr'
  intro σ
  rw [← T.integralClass_zero, map_sub, sub_eq_zero]
  exact Iff.rfl

end EndoscopicTorus

namespace MatrixPairing

variable {W : Type u} [Group W] [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {b : W → ComplexGL B.n} {U : EndoscopicDatum B b}
  {T : EndoscopicTorus L} {H : GroupScheme (Spec (CommRingCat.of F))}
  (P : MatrixPairing T H U)

/-- On the common kernel of the quotient and split projections a period
class has a well-defined logarithm. Its vanishing tests the sum of the images. -/
theorem mem_moving_split (l : Log (Adelic.X T.R.T)) :
    project (cocharacterMap T.R.v).toLinearMap l ∈ T.movingPeriods ⊔ P.splitLog.range ↔
    ∀ x, cocharacterMap T.R.v x = 0 → P.splitProj x = 0 → l x = 0 := by
  let v := (cocharacterMap T.R.v).toLinearMap
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨m, hm, _, ⟨w,rfl⟩, he⟩ x hv hx
    have hz : onKernel v m = 0 := (mem_move_iff v _).mp hm
    have h := congrArg (onKernel v) he
    rw [map_add, hz, zero_add, splitLog_apply] at h
    have h' : linear _ w (P.splitProj x) = l x := LinearMap.congr_fun h ⟨x, hv⟩
    rw [← h', hx, map_zero]
  · intro hk
    let p := P.splitProj.comp (LinearMap.ker v).subtype
    have ht : LinearMap.ker p ≤ LinearMap.ker (l.comp (LinearMap.ker v).subtype) :=
      fun x hx => hk x.val x.property hx
    obtain ⟨g,hg⟩ := log_factor p _ ht
    let w := (linear P.globalData.G.splitLattice).symm g
    refine ⟨project v l - P.splitLog w, ?_, _, ⟨w,rfl⟩, sub_add_cancel _ _⟩
    apply (mem_move_iff v _).mpr
    rw [map_sub, sub_eq_zero, splitLog_apply, show linear _ w = g from
      (linear _).apply_symm_apply g]
    exact hg.symm

/-- The integral functionals giving Galois-fixed classes in the sum of
the moving and split subgroups. -/
def characterForms : AddSubgroup (Module.Dual ℤ (Adelic.X T.R.T)) :=
  (T.fixedPeriods ⊓ (T.movingPeriods ⊔ P.splitLog.range)).comap T.integralClass.toAddMonoidHom

theorem mem_characterForms (χ : Module.Dual ℤ (Adelic.X T.R.T)) :
    χ ∈ P.characterForms ↔
    (∀ σ, ∃ ψ : Module.Dual ℤ (Adelic.X T.R.V), ψ.comp (cocharacterMap T.R.v).toLinearMap =
      χ.comp (geometricAction F T.R.T σ) - χ) ∧
    (∀ x, cocharacterMap T.R.v x = 0 → P.splitProj x = 0 → χ x = 0) := by
  change T.integralClass χ ∈ T.fixedPeriods ∧
    project _ (integral _ χ) ∈ T.movingPeriods ⊔ P.splitLog.range ↔ _
  rw [T.integralClass_fixed, P.mem_moving_split]
  simp only [integral_apply, Int.cast_eq_zero]

/-- Send a character form to its logarithm class. -/
def formClass : P.characterForms →+ T.Periods :=
  T.integralClass.toAddMonoidHom.comp P.characterForms.subtype

theorem formClass_range :
    P.formClass.range = (P.matrixExp.ker ⊓ T.fixedPeriods) ⊓
      (T.movingPeriods ⊔ P.splitLog.range) := by
  ext e
  change (∃ χ : P.characterForms, T.integralClass χ.val = e) ↔
    (P.matrixExp e = 0 ∧ e ∈ T.fixedPeriods) ∧ e ∈ T.movingPeriods ⊔ P.splitLog.range
  rw [P.matrixExp_eq_zero, exp_eq_zero]
  constructor
  · rintro ⟨χ,rfl⟩
    exact ⟨⟨⟨χ.val,rfl⟩,χ.property.1⟩,χ.property.2⟩
  · rintro ⟨⟨⟨χ,rfl⟩,hf⟩,hm⟩
    exact ⟨⟨χ,hf,hm⟩,rfl⟩

theorem integralClass_split (φ : Module.Dual ℤ P.globalData.G.splitLattice) :
    T.integralClass (φ.comp P.splitProj) =
      P.splitLog (periods P.globalData.G.splitLattice φ) := by
  rw [splitLog_apply, linear_periods]
  rfl

/-- Pull back the integral dual of the split lattice to the form group. -/
def splitForm : Module.Dual ℤ P.globalData.G.splitLattice →+ P.characterForms :=
  (LinearMap.lcomp ℤ ℤ P.splitProj).toAddMonoidHom.codRestrict _ fun φ => by
    change T.integralClass (φ.comp P.splitProj) ∈ T.fixedPeriods ⊓
      (T.movingPeriods ⊔ P.splitLog.range)
    rw [P.integralClass_split]
    exact ⟨P.splitLog_fixed ⟨_,rfl⟩,
      (show P.splitLog.range ≤ T.movingPeriods ⊔ P.splitLog.range from le_sup_right) ⟨_,rfl⟩⟩

theorem formClass_splitForm (φ : Module.Dual ℤ P.globalData.G.splitLattice) :
    P.formClass (P.splitForm φ) = P.splitLog (periods P.globalData.G.splitLattice φ) :=
  P.integralClass_split φ

end MatrixPairing

end Langlands.Stabilization.TwistedElliptic
