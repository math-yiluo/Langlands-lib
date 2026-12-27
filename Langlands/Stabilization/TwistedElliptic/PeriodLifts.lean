import Langlands.Stabilization.TwistedElliptic.PeriodTorus

/-! # Central lifts in the period space -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme TorusClass PeriodSpace Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic
  Coefficient RelativeCentre

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}

attribute [local instance] EndoscopicTorus.freeV

namespace EndoscopicTorus

variable (T : EndoscopicTorus L)

/-- The subgroup of Galois-fixed logarithm classes. -/
def fixedPeriods : AddSubgroup T.Periods :=
  (PeriodSpace.fixed (cocharacterMap T.R.v)).toAddSubgroup

/-- The image of the dual of the quotient torus in the period space. -/
def movingPeriods : AddSubgroup T.Periods :=
  (LinearMap.range (move (cocharacterMap T.R.v).toLinearMap)).toAddSubgroup

end EndoscopicTorus

namespace MatrixPairing.NormMark

variable {W : Type u} [Group W] [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {b : W → ComplexGL B.n} {U : EndoscopicDatum B b} {A : EllipticEndoscopy L}
  {P : MatrixPairing A.E.torus A.M.group U}
  (h : P.NormMark) (hB : B.toMatrixLGroup.IsReductiveModel) (hU : HasDiagonalCartan U.dual)

/-- Evaluate a central lift on the relative character module and pull it
back to the quotient torus before taking its logarithm class. -/
def periodLifts : Additive (centralLifts U) →+ A.E.torus.Periods :=
  (fromFixed (cocharacterMap A.E.torus.R.v) h.relativePresentation.proj).comp
    (onLifts P.globalData hB hU).toAdditive

theorem periodLifts_apply (z : Additive (centralLifts U)) :
    h.periodLifts hB hU z =
      move (cocharacterMap A.E.torus.R.v).toLinearMap
        ((coord (relative P.globalData).toRepresentation
          (Additive.ofMul (onLifts P.globalData hB hU z.toMul))).comp
            h.relativePresentation.proj.toLinearMap) := rfl

/-- The period class depends faithfully on the coset modulo the endoscopic dual. -/
theorem periodLifts_eq_zero (z : Additive (centralLifts U)) :
    h.periodLifts hB hU z = 0 ↔ z.toMul.val ∈ U.dual := by
  have hi := fromFixed_injective (cocharacterMap A.E.torus.R.v) h.relativePresentation.proj
    (A.E.torus.log_pull_injective P.matrixTwist.twist_finite) h.relativePresentation.onto
  rw [periodLifts, AddMonoidHom.comp_apply, map_eq_zero_iff _ hi]
  change onLifts P.globalData hB hU z.toMul = 1 ↔ _
  rw [← MonoidHom.mem_ker, onLifts_ker, MonoidHom.mem_ker]
  exact QuotientGroup.eq_one_iff (⟨z.toMul.val, z.toMul.property.2⟩ : U.aut)

/-- Exponentiation gives the commutator with the twisting matrix. -/
theorem matrixExp_periodLifts (z : Additive (centralLifts U)) :
    (P.matrixExp (h.periodLifts hB hU z)).toMul =
      U.s * z.toMul.val * U.s⁻¹ * z.toMul.val⁻¹ := by
  let t : center B.toMatrixLGroup := ⟨z.toMul.val, z.toMul.property.1⟩
  obtain ⟨y, hy, he⟩ := twist_eval P.globalData t
  have ht : (y * t⁻¹).val = U.s * z.toMul.val * U.s⁻¹ * z.toMul.val⁻¹ := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, hy]
  refine (P.matrixExp_eq_of_eval _ (y * t⁻¹) ?_).trans ht
  intro x
  rw [periodLifts_apply, exp_move]
  change P.globalData.G.eval t
    (ofAdd (h.relativePresentation.proj (cocharacterMap A.E.torus.R.v x)).val) =
    P.globalData.G.eval (y * t⁻¹) (ofAdd (A.E.torus.ambientPresentation.proj x))
  rw [h.relativePresentation_v, difference_val, ofAdd_sub, map_div, div_eq_mul_inv,
    map_mul, map_inv, MonoidHom.mul_apply, MonoidHom.inv_apply, he]

/-- The range is the fixed part of the moving torus with central exponential. -/
theorem mem_periodLifts_range (e : A.E.torus.Periods) :
    e ∈ (h.periodLifts hB hU).range ↔
      e ∈ A.E.torus.movingPeriods ⊓ A.E.torus.fixedPeriods ∧ (P.matrixExp e).toMul ∈ center B.toMatrixLGroup := by
  have hex (x : Adelic.X A.E.torus.R.V) : h.relativePresentation.proj x = 0 ↔
      ∃ y, cocharacterMap A.E.torus.R.v (cocharacterMap A.E.torus.R.r y) = x := by
    rw [h.relativePresentation.exact_iff]
    simp only [cocharacterMap_comp]
  rw [P.matrixExp_central]
  have he := mem_fromFixed_range (cocharacterMap A.E.torus.R.v) h.relativePresentation.proj
    (A.E.torus.log_pull_injective P.matrixTwist.twist_finite) h.relativePresentation.onto
    (cocharacterMap A.E.torus.R.r).toLinearMap hex e
  refine Iff.trans ?_ he
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨Additive.ofMul (onLifts P.globalData hB hU z.toMul), rfl⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨z, hz⟩ := onLifts_surjective P.globalData hB hU w.toMul
    exact ⟨Additive.ofMul z, congrArg (fromFixed (cocharacterMap A.E.torus.R.v)
      h.relativePresentation.proj) (congrArg Additive.ofMul hz)⟩

end MatrixPairing.NormMark

end Langlands.Stabilization.TwistedElliptic
