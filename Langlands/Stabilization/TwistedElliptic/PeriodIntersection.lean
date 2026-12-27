import Langlands.Stabilization.TwistedElliptic.PeriodSplit
import Mathlib.Algebra.Category.Grp.Injective

/-! # The intersection of the split and moving subgroups -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme TorusClass PeriodSpace Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic
  Coefficient RelativeCentre SplitExponential

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

namespace PeriodSpace

variable {M N : Type} [AddCommGroup M] [AddCommGroup N] (v : M →ₗ[ℤ] N)

/-- An additive logarithm vanishing on the kernel factors through the map,
even when the image is not saturated. -/
theorem log_factor (l : Log M) (h : LinearMap.ker v ≤ LinearMap.ker l) :
    ∃ g : Log N, g.comp v = l := by
  let i := (LinearMap.range v).subtype.comp v.quotKerEquivRange.toLinearMap
  have hi : Function.Injective i := Subtype.val_injective.comp v.quotKerEquivRange.injective
  obtain ⟨g, hg⟩ := (Module.Baer.of_divisible ℂ).extension_property i hi
    ((LinearMap.ker v).liftQ l h)
  exact ⟨g, LinearMap.ext fun x => LinearMap.congr_fun hg ((LinearMap.ker v).mkQ x)⟩

/-- Restrict the logarithm to the kernel, where all the quotient periods vanish. -/
def onKernel : Space v →ₗ[ℤ] Log (LinearMap.ker v) :=
  (LinearMap.range ((integral M).comp (LinearMap.lcomp ℤ ℤ v))).liftQ
    (LinearMap.lcomp ℤ ℂ (LinearMap.ker v).subtype) (by
      rintro _ ⟨χ, rfl⟩
      apply LinearMap.ext
      intro x
      change (χ (v x.val) : ℂ) = 0
      rw [LinearMap.mem_ker.mp x.property, map_zero, Int.cast_zero])

theorem onKernel_project (l : Log M) (x : LinearMap.ker v) :
    onKernel v (project v l) x = l x.val := rfl

theorem mem_move_iff [Module.Free ℤ N] (e : Space v) :
    e ∈ LinearMap.range (move v) ↔ onKernel v e = 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨l, rfl⟩ := exponential_surjective N z
    rw [move_exponential]
    apply LinearMap.ext
    intro x
    rw [onKernel_project, LinearMap.comp_apply, LinearMap.mem_ker.mp x.property, map_zero]
    rfl
  · obtain ⟨l, rfl⟩ := project_surjective v e
    intro h
    obtain ⟨g,rfl⟩ := log_factor v l fun x hx =>
      LinearMap.congr_fun h (⟨x,hx⟩ : LinearMap.ker v)
    exact ⟨_, move_exponential v g⟩

end PeriodSpace

attribute [local instance] SplitExponential.free SplitExponential.finite EndoscopicTorus.freeV

namespace MatrixPairing

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {W : Type u} [Group W] [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {b : W → ComplexGL B.n} {U : EndoscopicDatum B b}
  {T : EndoscopicTorus L} {H : GroupScheme (Spec (CommRingCat.of F))}
  (P : MatrixPairing T H U)

/-- A fixed cocharacter downstairs has a positive multiple with a fixed lift. -/
theorem fixed_multiple (x : P.globalData.G.splitLattice) (hx : P.globalData.θ x = x) :
    ∃ (n : ℕ) (y : Adelic.X T.R.T), 0 < n ∧ cocharacterMap T.R.v y = 0 ∧
      P.splitProj y = n • x := by
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp P.matrixTwist.twist_finite
  obtain ⟨z,hz⟩ := P.splitProj_surjective x
  refine ⟨n, T.twistSum n z, hn, ?_, ?_⟩
  · have h : T.twistX (T.twistSum n z) = T.twistSum n z := by
      rw [T.twistSum_apply, map_sum, ← RootOrbit.sum_range_shift_one
        (fun k => (T.twistX ^ k) z) n (by rw [hp, pow_zero])]
      simp only [pow_succ', LinearEquiv.mul_apply]
    apply T.cocharacterMap_image_injective
    rw [T.image_v, h, sub_self, map_zero]
  · have h (k : ℕ) : P.splitProj ((T.twistX ^ k) z) = x := by
      induction k with
      | zero => rw [pow_zero]; exact hz
      | succ k ih => rw [pow_succ', LinearEquiv.mul_apply, P.splitProj_twist, ih, hx]
    rw [T.twistSum_apply, map_sum]
    simp only [h, Finset.sum_const, Finset.card_range]

/-- Membership of a split logarithm in the moving image forces it to be
a twist difference already on the space of logarithms. -/
theorem exists_diff (w : Coords P.globalData.G.splitLattice)
    (hw : P.splitLog w ∈ T.movingPeriods) :
    ∃ v, diff P.globalData.θ v = w := by
  let d := P.globalData.θ.toLinearMap - LinearMap.id
  have hz := (mem_move_iff (cocharacterMap T.R.v).toLinearMap _).mp hw
  have hk : LinearMap.ker d ≤ LinearMap.ker (linear _ w) := by
    intro x hx
    obtain ⟨n,y,hn,hy,hp⟩ := P.fixed_multiple x (sub_eq_zero.mp (LinearMap.mem_ker.mp hx))
    have h : linear _ w (P.splitProj y) = 0 :=
      LinearMap.congr_fun hz ⟨y,hy⟩
    rw [hp, map_nsmul, nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
  obtain ⟨g,hg⟩ := log_factor d _ hk
  refine ⟨(linear _).symm g, (linear _).injective ?_⟩
  rw [linear_diff, LinearEquiv.apply_symm_apply, ← hg]
  exact LinearMap.ext fun x => (map_sub g (P.globalData.θ x) x).symm

namespace NormMark

variable {A : EllipticEndoscopy L} {Q : MatrixPairing A.E.torus A.M.group U}
  (h : Q.NormMark) (hB : B.toMatrixLGroup.IsReductiveModel) (hU : HasDiagonalCartan U.dual)

/-- The moving and split subgroups intersect in the image of the central
lifts belonging to the neutral fixed centre. -/
theorem split_image (e : A.E.torus.Periods) :
    e ∈ A.E.torus.movingPeriods ⊓ Q.splitLog.range ↔
    ∃ z : Additive (centralLifts U), z.toMul.val ∈ neutral (fixedG B) ∧
      h.periodLifts hB hU z = e := by
  constructor
  · rintro ⟨he, w, rfl⟩
    obtain ⟨v, rfl⟩ := Q.exists_diff w he
    exact ⟨Additive.ofMul ⟨_, Q.atLog_mem_lifts hB hU v⟩, mem_neutral Q.globalData v,
      h.periodLifts_atLog hB hU v _ rfl⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨v,hv⟩ := (neutral_iff Q.globalData _).mp hz
    exact ⟨((h.mem_periodLifts_range hB hU _).mp ⟨z,rfl⟩).1.1,
      _, (h.periodLifts_atLog hB hU v z hv.symm).symm⟩

end NormMark

end MatrixPairing

end Langlands.Stabilization.TwistedElliptic
