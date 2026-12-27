import Langlands.Stabilization.TwistedElliptic.PeriodLifts
import Langlands.Stabilization.TwistedElliptic.SplitExponential

/-! # Split logarithms inside the period space -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative Representation
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme TorusClass PeriodSpace Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic
  Coefficient RelativeCentre SplitExponential

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

attribute [local instance] SplitExponential.free SplitExponential.finite EndoscopicTorus.freeV

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {W : Type u} [Group W] [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {b : W → ComplexGL B.n} {U : EndoscopicDatum B b}
  {T : EndoscopicTorus L} {H : GroupScheme (Spec (CommRingCat.of F))}
  (P : MatrixPairing T H U)

/-- The projection on cocharacters to the free quotient of centre coinvariants. -/
def splitProj : Adelic.X T.R.T →ₗ[ℤ] P.globalData.G.splitLattice :=
  P.globalData.G.splitMap.comp T.ambientPresentation.proj.toLinearMap

theorem splitProj_surjective : Function.Surjective P.splitProj :=
  (RationalPairing.split_surjective P.globalData).comp T.ambientPresentation.onto

theorem splitProj_twist (x : Adelic.X T.R.T) :
    P.splitProj (T.twistX x) = P.globalData.θ (P.splitProj x) := rfl

theorem splitMap_galois (σ : Gal(AlgebraicClosure F/F)) (m : P.globalData.G.M) :
    P.globalData.G.splitMap (P.globalData.G.ρ σ m) = P.globalData.G.splitMap m :=
  congrArg (Submodule.torsion ℤ (Coinvariants P.globalData.G.ρ)).mkQ
    (Coinvariants.mk_self_apply P.globalData.G.ρ σ m)

/-- Pull a split logarithm back to the maximal torus and take its class. -/
def splitLog : Coords P.globalData.G.splitLattice →+ T.Periods :=
  (project (cocharacterMap T.R.v).toLinearMap).toAddMonoidHom.comp
    ((LinearMap.lcomp ℤ ℂ P.splitProj).toAddMonoidHom.comp
      (linear P.globalData.G.splitLattice).toAddEquiv.toAddMonoidHom)

theorem splitLog_apply (v : Coords P.globalData.G.splitLattice) :
    P.splitLog v = project (cocharacterMap T.R.v).toLinearMap
      ((linear _ v).comp P.splitProj) := rfl

theorem splitLog_fixed : P.splitLog.range ≤ T.fixedPeriods := by
  rintro _ ⟨v,rfl⟩
  apply (PeriodSpace.mem_fixed (cocharacterMap T.R.v) _).mpr
  intro σ
  rw [splitLog_apply, pull_project]
  apply congrArg (project _)
  refine LinearMap.ext fun x => congrArg (linear _ v) ?_
  exact P.splitMap_galois σ (T.ambientPresentation.proj x)

theorem matrixExp_splitLog (v : Coords P.globalData.G.splitLattice) :
    (P.matrixExp (P.splitLog v)).toMul = (atLog P.globalData v).toMul.val := by
  apply P.matrixExp_eq_of_eval
  intro x
  exact (eval_atLog P.globalData v (T.ambientPresentation.proj x)).symm

theorem neutral_iff_splitLog (t : ComplexGL B.n) :
    t ∈ neutral (fixedG B) ↔ ∃ e ∈ P.splitLog.range, (P.matrixExp e).toMul = t := by
  rw [neutral_iff P.globalData]
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_, ⟨v,rfl⟩, P.matrixExp_splitLog v⟩
  · rintro ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨v, (P.matrixExp_splitLog v).symm⟩

theorem splitLog_periods :
    (P.matrixExp.comp P.splitLog).ker = (periods P.globalData.G.splitLattice).range := by
  ext v
  rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, ← Additive.toMul.injective.eq_iff,
    matrixExp_splitLog, ← atLog_eq_zero]
  exact ⟨fun h => Additive.toMul.injective (Subtype.ext h),
    fun h => congrArg (fun t => (Additive.toMul t).val) h⟩

theorem splitLog_continuous : Continuous (fun v => (P.matrixExp (P.splitLog v)).toMul) := by
  simp only [matrixExp_splitLog]
  exact continuous_subtype_val.comp (continuous_atLog P.globalData)

theorem splitLog_open : IsOpenMap (fun v => (⟨(P.matrixExp (P.splitLog v)).toMul,
    (P.neutral_iff_splitLog _).mpr ⟨_, ⟨v,rfl⟩, rfl⟩⟩ : neutral (fixedG B))) := by
  have h : (fun v => (⟨(P.matrixExp (P.splitLog v)).toMul,
      (P.neutral_iff_splitLog _).mpr ⟨_, ⟨v,rfl⟩, rfl⟩⟩ : neutral (fixedG B))) =
      fun v => toNeutral P.globalData (ofAdd v) :=
    funext fun v => Subtype.ext (P.matrixExp_splitLog v)
  rw [h]
  exact open_toNeutral P.globalData

theorem atLog_mem_lifts (hB : B.toMatrixLGroup.IsReductiveModel) (hU : HasDiagonalCartan U.dual)
    (v : Coords P.globalData.G.splitLattice) :
    (atLog P.globalData v).toMul.val ∈ centralLifts U := by
  apply (lift_iff P.globalData hB hU _).mpr
  intro σ m
  change P.globalData.G.eval (atLog P.globalData v).toMul
    (ofAdd (P.globalData.G.ρ σ m.val)) = P.globalData.G.eval _ (ofAdd m.val)
  rw [eval_atLog, eval_atLog, P.splitMap_galois]

namespace NormMark

variable {A : EllipticEndoscopy L} {Q : MatrixPairing A.E.torus A.M.group U}
  (h : Q.NormMark) (hB : B.toMatrixLGroup.IsReductiveModel) (hU : HasDiagonalCartan U.dual)

/-- On the neutral fixed centre, lifting to the period space agrees with
the difference of logarithms before and after the twist. -/
theorem periodLifts_atLog (v : Coords Q.globalData.G.splitLattice)
    (z : Additive (centralLifts U)) (hz : z.toMul.val = (atLog Q.globalData v).toMul.val) :
    h.periodLifts hB hU z = Q.splitLog (diff Q.globalData.θ v) := by
  let l := linear Q.globalData.G.splitLattice v
  let f := (l.comp Q.globalData.G.splitMap).comp
    ((relative Q.globalData).toSubmodule.subtype.comp h.relativePresentation.proj.toLinearMap)
  have he : (coord (relative Q.globalData).toRepresentation
      (Additive.ofMul (onLifts Q.globalData hB hU z.toMul))).comp
        h.relativePresentation.proj.toLinearMap = exponential _ f := by
    apply LinearMap.ext
    intro x
    apply Additive.toMul.injective
    let t : center B.toMatrixLGroup := ⟨_, z.toMul.property.1⟩
    have ht : t = (atLog Q.globalData v).toMul := Subtype.ext hz
    change Q.globalData.G.eval t (ofAdd (h.relativePresentation.proj x).val) = _
    rw [ht, eval_atLog]
    rfl
  rw [periodLifts_apply, he, move_exponential, splitLog_apply, linear_diff]
  apply congrArg (project _)
  apply LinearMap.ext
  intro x
  change l (Q.globalData.G.splitMap
    (h.relativePresentation.proj (cocharacterMap A.E.torus.R.v x)).val) =
    l (Q.globalData.θ (Q.splitProj x)) - l (Q.splitProj x)
  rw [h.relativePresentation_v, difference_val, map_sub, map_sub, splitProj,
    LinearMap.comp_apply, Q.globalData.descends]
  rfl

end NormMark

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
