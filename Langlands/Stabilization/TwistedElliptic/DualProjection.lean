import Langlands.Stabilization.TwistedElliptic.ProjectionIndex
import Mathlib.LinearAlgebra.Dual.BaseChange

/-! # Invariant projection for the transpose twist -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic

open Coefficient TensorProduct

section Quotient

variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

private def reduced (d : V →ₗ[ℚ] V) : (V ⧸ d.ker) →ₗ[ℚ] (V ⧸ d.ker) :=
  d.ker.mapQ d.ker d (by
    intro x hx
    change d (d x) = 0
    rw [show d x = 0 from hx, map_zero])

/-- The pairing `(y,x) ↦ E y (d x)` identifies the quotient by the
kernel of the transpose with the dual of the quotient by the kernel. -/
def quotientDualEquiv (d : V →ₗ[ℚ] V) (e : W →ₗ[ℚ] W)
    (E : W ≃ₗ[ℚ] Module.Dual ℚ V) (h : ∀ y x, E (e y) x = E y (d x)) :
    (W ⧸ e.ker) ≃ₗ[ℚ] Module.Dual ℚ (V ⧸ d.ker) := by
  have hd (y) : E (e y) = d.dualMap (E y) := LinearMap.ext (h y)
  have hr : e.range.map E.toLinearMap = d.ker.dualAnnihilator := by
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker]
    ext φ
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨E y, (hd y).symm⟩
    · rintro ⟨ψ, rfl⟩
      obtain ⟨y, rfl⟩ := E.surjective ψ
      exact ⟨e y, ⟨y, rfl⟩, hd y⟩
  exact (e.quotKerEquivRange.trans (E.ofSubmodules _ _ hr)).trans
    d.ker.dualQuotEquivDualAnnihilator.symm

theorem quotientDualEquiv_apply (d : V →ₗ[ℚ] V) (e : W →ₗ[ℚ] W)
    (E : W ≃ₗ[ℚ] Module.Dual ℚ V) (h : ∀ y x, E (e y) x = E y (d x)) (y : W) (x : V) :
    quotientDualEquiv d e E h (e.ker.mkQ y) (d.ker.mkQ x) = E y (d x) :=
  h y x

private theorem reduced_det [FiniteDimensional ℚ V] (d : V →ₗ[ℚ] V) (e : W →ₗ[ℚ] W)
    (E : W ≃ₗ[ℚ] Module.Dual ℚ V) (h : ∀ y x, E (e y) x = E y (d x)) :
    (reduced e).det = (reduced d).det := by
  let B := quotientDualEquiv d e E h
  have hc : B.toLinearMap ∘ₗ reduced e ∘ₗ B.symm.toLinearMap = (reduced d).dualMap := by
    apply LinearMap.ext
    intro φ
    obtain ⟨w, rfl⟩ := B.surjective φ
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    obtain ⟨y, rfl⟩ := e.ker.mkQ_surjective w
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := d.ker.mkQ_surjective z
    exact h (e y) x
  rw [← LinearMap.det_conj (reduced e) B, hc, LinearMap.det_dualMap]

end Quotient

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  [Module.Free ℤ X] [Module.Finite ℤ X]

/-- The determinant on the quotient by the fixed space is unchanged by
transposing an integral twist. This holds even without semisimplicity. -/
theorem quotientDet_transpose (θ : X ≃ₗ[ℤ] X) (σ : Y ≃ₗ[ℤ] Y)
    (E : Y ≃ₗ[ℤ] Module.Dual ℤ X) (h : ∀ y x, E (σ y) x = E y (θ x)) :
    quotientDet ℚ σ = quotientDet ℚ θ := by
  let b := TensorProduct.isBaseChange ℤ X ℚ
  let B := (E.baseChange ℤ ℚ _ _).trans b.toDualBaseChange
  refine congrArg abs (reduced_det ((1 - θ.toLinearMap).baseChange ℚ)
    ((1 - σ.toLinearMap).baseChange ℚ) B ?_)
  intro y x
  induction y using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv]
  | tmul a y =>
    induction x using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul c x =>
      have hb (a : ℚ) (y : Y) (c : ℚ) (x : X) :
          B (a ⊗ₜ[ℤ] y) (c ⊗ₜ[ℤ] x) = c * (a * algebraMap ℤ ℚ (E y x)) := by
        rw [show c ⊗ₜ[ℤ] x = c • TensorProduct.mk ℤ ℚ X 1 x by
          rw [TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
        simp only [B, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, map_smul,
          b.toDualBaseChange_tmul, smul_eq_mul]
      simp only [LinearMap.baseChange_tmul, hb, LinearMap.sub_apply, Module.End.one_apply,
        LinearEquiv.coe_coe, map_sub, h]

/-- A nonzero quotient determinant rules out a nontrivial Jordan block at one. -/
theorem semisimple_of_quotientDet_ne_zero (θ : X ≃ₗ[ℤ] X) (hne : quotientDet ℚ θ ≠ 0) :
    let d := θ.toLinearMap - 1
    ∀ x, d (d x) = 0 → d x = 0 := by
  let f := 1 - θ.toLinearMap
  let d := f.baseChange ℚ
  have hi : Function.Injective (reduced d) := by
    apply LinearMap.ker_eq_bot.mp
    rw [← LinearMap.isUnit_iff_ker_eq_bot, LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact fun h => hne (show |(reduced d).det| = 0 by rw [h, abs_zero])
  intro _ x hx
  have hx' : f (f x) = 0 := by
    rw [show f = -(θ.toLinearMap - 1) by unfold f; abel]
    rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, neg_neg]
    exact hx
  have hk : d.ker.mkQ (1 ⊗ₜ[ℤ] x) = 0 := by
    apply hi
    rw [map_zero]
    change d.ker.mkQ (d (1 ⊗ₜ[ℤ] x)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
    simp only [d, LinearMap.baseChange_tmul, hx', tmul_zero]
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker] at hk
  have hfx : f x = 0 := by
    apply (Module.Free.chooseBasis ℤ X).eval_injective
    apply LinearMap.ext
    intro φ
    have hh := congrArg (φ.baseChange ℚ) hk
    simp only [d, LinearMap.baseChange_tmul, Module.Dual.baseChange_apply_tmul, map_zero,
      zsmul_eq_mul, mul_one, Int.cast_eq_zero] at hh
    change φ (f x) = φ 0
    rw [hh, map_zero]
  change (θ.toLinearMap - 1) x = 0
  rw [show θ.toLinearMap - 1 = -f by unfold f; abel, LinearMap.neg_apply, hfx, neg_zero]

/-- Compute the invariant-character projection index on the transpose lattice
from the quotient determinant on the original lattice. -/
theorem invariantProjection_transpose (θ : X ≃ₗ[ℤ] X) (σ : Y ≃ₗ[ℤ] Y)
    (E : Y ≃ₗ[ℤ] Module.Dual ℤ X) (h : ∀ y x, E (σ y) x = E y (θ x))
    (hθ : let d := θ.toLinearMap - 1; ∀ x, d (d x) = 0 → d x = 0) :
    Function.Injective (invariantProjection σ) ∧
    (quotientDet ℚ θ : ℝ) = ((invariantProjection σ).range.index : ℝ) := by
  let _ := Module.Free.of_equiv E.symm
  let _ := Module.Finite.equiv E.symm
  have he := quotientDet_transpose θ σ E h
  have hs := semisimple_of_quotientDet_ne_zero σ
    (he.symm ▸ (quotientDeterminant θ hθ).2.2.2.ne')
  rw [← he]
  exact invariantProjection_index σ hs

/-- Equality of the two integral indices, with torsion retained. -/
theorem invariantProjection_index_eq (θ : X ≃ₗ[ℤ] X) (σ : Y ≃ₗ[ℤ] Y)
    (E : Y ≃ₗ[ℤ] Module.Dual ℤ X) (h : ∀ y x, E (σ y) x = E y (θ x))
    (hθ : let d := θ.toLinearMap - 1; ∀ x, d (d x) = 0 → d x = 0) :
    (invariantProjection θ).range.index = (invariantProjection σ).range.index := by
  exact_mod_cast (invariantProjection_index θ hθ).2.symm.trans
    (invariantProjection_transpose θ σ E h hθ).2

end Langlands.Stabilization.TwistedElliptic
