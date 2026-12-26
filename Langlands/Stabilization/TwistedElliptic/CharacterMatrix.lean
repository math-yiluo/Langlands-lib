import Langlands.Stabilization.TwistedElliptic.CoefficientIndices
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.Basic.Real.Basic

/-! # The index of a character map and its real transpose -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic

open scoped Matrix

variable {X Y T : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup T] {n : ℕ}

/-- Free character coordinates on the connected group and lifts of free
coordinates together with a torsion summand on the centralizer. -/
structure CharacterCoordinates (X Y T : Type*) [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup T] (n : ℕ) where
  source : (Fin n → ℤ) ≃+ X
  target : ((Fin n → ℤ) × T) ≃+ Y

namespace CharacterCoordinates

variable (E : CharacterCoordinates X Y T n) (f : X →+ Y)

/-- Forget the second summand after writing a character in target coordinates. -/
def freePart : Y →+ (Fin n → ℤ) :=
  (AddMonoidHom.fst _ _).comp E.target.symm.toAddMonoidHom

/-- The induced map of the two free lattices. -/
def freeMap : Module.End ℤ (Fin n → ℤ) :=
  ((E.freePart.comp f).comp E.source.toAddMonoidHom).toIntLinearMap

/-- The matrix on logarithms, dual to the map on characters. -/
def onLogs : Module.End ℝ (Fin n → ℝ) :=
  Matrix.toLin' ((Int.castRingHom ℝ).mapMatrix (LinearMap.toMatrix' (E.freeMap f)))ᵀ

private def kernelEquiv : E.freePart.ker ≃ T where
  toFun z := (E.target.symm z.val).2
  invFun t := ⟨E.target (0, t), by
    change (E.target.symm (E.target (0, t))).1 = 0
    rw [E.target.symm_apply_apply]⟩
  left_inv z := by
    apply Subtype.ext
    have h : (E.target.symm z.val).1 = 0 := z.property
    change E.target (0, (E.target.symm z.val).2) = z.val
    rw [← h, Prod.mk.eta, E.target.apply_symm_apply]
  right_inv t := by simp

private theorem freePart_surjective : Function.Surjective E.freePart := by
  intro z
  refine ⟨E.target (z, 0), ?_⟩
  change (E.target.symm (E.target (z, 0))).1 = z
  rw [E.target.symm_apply_apply]

theorem det_onLogs :
    LinearMap.det (E.onLogs f) = ((LinearMap.det (E.freeMap f) : ℤ) : ℝ) := by
  rw [← LinearMap.det_toMatrix', onLogs, LinearMap.toMatrix'_toLin', Matrix.det_transpose,
    ← RingHom.map_det, LinearMap.det_toMatrix']
  rfl

theorem freeMap_injective [Finite T] (hf : Function.Injective f) :
    Function.Injective (E.freeMap f) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hz : (E.target.symm (f (E.source x))).1 = 0 := hx
  apply (smul_eq_zero_iff_right (Nat.card_pos (α := T)).ne').mp
  apply E.source.injective
  apply hf
  apply E.target.symm.injective
  rw [map_zero, map_zero, map_zero, map_nsmul, map_nsmul, map_nsmul]
  exact Prod.ext ((congrArg (Nat.card T • ·) hz).trans (smul_zero _)) card_nsmul_eq_zero'

theorem det_onLogs_ne_zero [Finite T] (hf : Function.Injective f) :
    LinearMap.det (E.onLogs f) ≠ 0 := by
  rw [E.det_onLogs, Ne, Int.cast_eq_zero, LinearMap.det_eq_zero_iff_ker_ne_bot,
    not_ne_iff, LinearMap.ker_eq_bot]
  exact E.freeMap_injective f hf

/-- The index includes the whole finite summand, even if the characters
in the image have nontrivial coordinates in that summand. -/
theorem index_eq (hf : Function.Injective (E.freeMap f)) :
    (f.range.index : ℝ) = |LinearMap.det (E.onLogs f)| * Nat.card T := by
  have hi : Function.Injective (E.freePart.comp f) := by
    intro x y h
    obtain ⟨x, rfl⟩ := E.source.surjective x
    obtain ⟨y, rfl⟩ := E.source.surjective y
    exact congrArg E.source (hf h)
  have h := restriction_indices f E.freePart hi
  rw [AddMonoidHom.range_eq_top.mpr E.freePart_surjective, AddSubgroup.index_top, mul_one,
    Nat.card_congr E.kernelEquiv] at h
  have hr : (E.freeMap f).toAddMonoidHom.range = (E.freePart.comp f).range := by
    change ((E.freePart.comp f).comp E.source.toAddMonoidHom).range = _
    rw [AddMonoidHom.range_comp, AddMonoidHom.range_eq_top.mpr E.source.surjective,
      AddSubgroup.map_top]
  have hc : (LinearMap.det (E.freeMap f)).natAbs = (E.freeMap f).toAddMonoidHom.range.index :=
    Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective _ hf)
  rw [h, ← hr, ← hc, Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs, E.det_onLogs]

/-- Character coordinates are sums of the basis vectors. -/
theorem expansion (z : Fin n → ℤ) :
    (∑ i, z i • (Pi.single i (1 : ℤ) : Fin n → ℤ)) = z := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply, apply_ite]

theorem eval_free (ℓ : (Fin n → ℤ) →+ ℝ) (z : Fin n → ℤ) :
    ℓ z = ∑ i, (z i : ℝ) * ℓ (Pi.single i 1) := by
  conv_lhs => rw [← expansion z]
  rw [map_sum]
  simp only [AddMonoidHom.map_zsmul]
  simp only [zsmul_eq_mul]

/-- Pairing the pullback of a character with an additive logarithm induces
the transpose map on logarithms. -/
theorem onLogs_eval [Finite T] (ℓ : Y →+ ℝ) :
    E.onLogs f (fun i => ℓ (E.target (Pi.single i 1, 0))) =
      fun j => ℓ (f (E.source (Pi.single j 1))) := by
  let u := ℓ.comp E.target.toAddMonoidHom
  have ht (t : T) : u (0, t) = 0 := by
    apply (smul_eq_zero_iff_right (Nat.card_pos (α := T)).ne').mp
    rw [← map_nsmul, Prod.smul_mk, smul_zero, card_nsmul_eq_zero']
    exact map_zero u
  have he (y : Y) : ℓ y = u (E.freePart y, 0) := by
    obtain ⟨⟨z, t⟩, rfl⟩ := E.target.surjective y
    change u (z, t) = u ((E.target.symm (E.target (z, t))).1, 0)
    rw [E.target.symm_apply_apply]
    calc
      u (z, t) = u ((z, 0) + (0, t)) := by simp
      _ = _ := by rw [map_add, ht, add_zero]
  funext j
  rw [he (f (E.source (Pi.single j 1)))]
  exact (eval_free (u.comp (AddMonoidHom.inl _ _)) (E.freePart (f (E.source (Pi.single j 1))))).symm

end CharacterCoordinates

end Langlands.Stabilization.TwistedElliptic
