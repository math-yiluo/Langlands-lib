import Langlands.Stabilization.TwistedElliptic.PairTateNorm
import Langlands.Stabilization.TwistedElliptic.MarkedNormalizer

/-! # The image of the cocharacter projection from the quotient torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.MatrixPairing

open GroupScheme Elliptic Elliptic.GaloisTransfer TorusClass RelativeCentre
open Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

private theorem detect_mem {M : Type} [AddCommGroup M] (S : Submodule ℤ M) (x : M)
    (h : ∀ χ : Multiplicative M →* ℂˣ, (∀ y ∈ S, χ (ofAdd y) = 1) → χ (ofAdd x) = 1) :
    x ∈ S := by
  by_contra hn
  have hne : S.mkQ x ≠ 0 := fun he => hn ((Submodule.Quotient.mk_eq_zero S).mp he)
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hne
  let χ : M →+ Additive ℂˣ := circleChar.comp (c.comp S.mkQ.toAddMonoidHom)
  have hχ := h χ.toMultiplicativeLeft (by
    intro y hy
    have hy' : S.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hy
    change Additive.toMul (circleChar (c (S.mkQ y))) = 1
    rw [hy', map_zero, map_zero]
    rfl)
  apply hc
  apply circleChar_injective
  rw [map_zero]
  exact Additive.toMul.injective hχ

variable {F : Type} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {W : Type u} [Group W] [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {b : W → ComplexGL B.n} {U : EndoscopicDatum B b} {A : EllipticEndoscopy L}
  (P : MatrixPairing A.E.torus A.M.group U)

/-- The marked torus of the endoscopic dual group agrees up to ambient conjugacy
with the image of the dual norm on the chosen ambient torus. -/
def NormMark : Prop :=
  ∃ q ∈ B.dual, ∀ x : ComplexGL B.n,
    x ∈ P.mark.range ↔ q * x * q⁻¹ ∈ ((P.ambient.model.embed A.E.torus.choice).comp A.E.torus.dualNorm).range

/-- For central elements, membership in the endoscopic group is detected by its marked torus. -/
theorem central_mem_mark (z : center B.toMatrixLGroup) : z.val ∈ U.dual ↔ z.val ∈ P.mark.range := by
  have h := (P.target.model.isDual A.markedChoice).2.2.2.1
  rw [P.target.dual_eq] at h
  refine ⟨fun hz => ?_, fun hz => P.mark_le hz⟩
  rw [← h]
  refine ⟨hz, Subgroup.mem_centralizer_iff.mpr ?_⟩
  exact fun y hy => Subgroup.mem_centralizer_iff.mp z.property.2 y (U.dual_le (P.mark_le hy))

variable {P}

/-- In ambient coordinates the intersection is the annihilator of the signed projection. -/
theorem NormMark.intersection (h : P.NormMark) (z : center B.toMatrixLGroup) :
    z.val ∈ U.dual ↔ ∀ y, P.globalData.G.eval z (ofAdd (A.E.torus.imageProjection y)) = 1 := by
  obtain ⟨q, hq, he⟩ := h
  have hc : q * z.val = z.val * q := Subgroup.mem_centralizer_iff.mp z.property.2 q hq
  rw [P.central_mem_mark, he, hc, mul_inv_cancel_right]
  let j := P.ambient.model.embed A.E.torus.choice
  let t := liftChar A.E.torus.choice (P.ambientCentre.eval z)
  have hj : j t = z.val := P.ambient.embed_eval L.quasiSplit.isConnectedReductive A.E.torus.choice z
  have hr : z.val ∈ (j.comp A.E.torus.dualNorm).range ↔ t ∈ A.E.torus.dualNorm.range := by
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w, (P.ambient.model.isDual A.E.torus.choice).1 (hw.trans hj.symm)⟩
    · rintro ⟨w, hw⟩
      exact ⟨w, (congrArg j hw).trans hj⟩
  rw [hr, A.E.torus.mem_dualNorm_range]
  apply forall_congr'
  intro y
  rw [A.E.torus.imageProjection_apply, ofAdd_neg, map_inv, inv_eq_one]
  rfl

/-- The signed map lands in, and surjects onto, the relative character module. -/
theorem NormMark.range_eq (h : P.NormMark) :
    LinearMap.range A.E.torus.imageProjection.toLinearMap = characters P.globalData := by
  ext m
  rw [mem_characters]
  constructor
  · rintro ⟨y, rfl⟩ z hz
    exact (h.intersection z).mp hz y
  · intro hm
    apply detect_mem
    intro χ hχ
    obtain ⟨z, rfl⟩ := P.globalData.G.eval.surjective χ
    exact hm z ((h.intersection z).mpr fun y => hχ _ ⟨y, rfl⟩)

end Langlands.Stabilization.TwistedElliptic.MatrixPairing
