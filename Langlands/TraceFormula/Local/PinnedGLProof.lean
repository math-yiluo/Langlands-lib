import Langlands.TraceFormula.Local.PinnedGLStatement

/-! # Calculation of the pinned twisted orbit of one in `GL₂` -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
open Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj Langlands.Endoscopy.SimultaneousTransfer.PointInstances

set_option autoImplicit false

namespace Langlands.TraceFormula.Local.PinnedGL

attribute [local instance] locallyOfFiniteType isAffine

universe u

variable {F : Type u} [Field F]

/-- The scheme automorphism on rational points. -/
theorem points_twist (x : rationalPoints (group F)) :
    points F (rationalPoints.map (twist F).hom x) =
      J F * GeneralLinear.matrixContragredient (Fin 2) F (points F x) * (J F)⁻¹ := by
  let c := GeneralLinear.contragredientIso (Fin 2) (CommRingCat.of F)
  have hc : points F (rationalPoints.map c.hom x) =
      GeneralLinear.matrixContragredient (Fin 2) F (points F x) := by
    unfold points GeneralLinear.rationalPointsEquiv
    rw [rationalPoints.map_apply, MulEquiv.trans_apply, MulEquiv.trans_apply]
    unfold c
    rw [GeneralLinear.pointsEquiv_contragredientIso]
    rfl
  rw [← hc, twist, adjointAt, Iso.trans_hom, rationalPoints.map_apply]
  change points F (x ≫ (c.hom.hom.hom ≫
    ((group F).innerIso ((points F).symm (J F))).hom.hom.hom)) = _
  rw [← Category.assoc, comp_innerIso_hom, constantPoint_self, map_mul, map_mul,
    map_inv, MulEquiv.apply_symm_apply, rationalPoints.map_apply]

/-- Change of the standard alternating form under a two-dimensional linear map. -/
theorem congr_J (g : Matrix (Fin 2) (Fin 2) F) :
    g * (J F).val * g.transpose = g.det • (J F).val := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, J, Matrix.det_fin_two] <;> ring

/-- In dimension two, the pinned twist divides the matrix by its determinant. -/
theorem twist_val (x : rationalPoints (group F)) :
    (points F (rationalPoints.map (twist F).hom x)).val =
      ((points F x).val.det)⁻¹ • (points F x).val := by
  rw [points_twist, Units.val_mul, Units.val_mul, GeneralLinear.matrixContragredient_coe]
  generalize points F x = g
  have h : g.val.transpose * (g⁻¹).val.transpose = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.transpose_one]
  have hd : g.val.det ≠ 0 := (Matrix.GeneralLinearGroup.det g).ne_zero
  calc
    _ = (g.val.det)⁻¹ • ((g.val.det • (J F).val) * (g⁻¹).val.transpose * ((J F)⁻¹).val) := by
      rw [Matrix.smul_mul, Matrix.smul_mul, inv_smul_smul₀ hd]
    _ = _ := by
      rw [← congr_J, Matrix.mul_assoc _ g.val.transpose, h, mul_one, Matrix.mul_assoc,
        ← Units.val_mul (J F), mul_inv_cancel, Units.val_one, mul_one]

/-- Matrix of a scalar rational point. -/
theorem centralPoint_val (c : Fˣ) :
    (points F (centralPoint F c)).val = c.val • (1 : Matrix (Fin 2) (Fin 2) F) := by
  rw [centralPoint, MulEquiv.apply_symm_apply]
  exact Algebra.algebraMap_eq_smul_one c.val

/-- Evaluation of the twisted orbit at the base point. -/
theorem conj_one (x : rationalPoints (group F)) :
    (rationalTwist (twist F)).conj x 1 =
      centralPoint F (Matrix.GeneralLinearGroup.det (points F x))⁻¹ := by
  change x⁻¹ * 1 * rationalPoints.map (twist F).hom x = _
  apply (points F).injective
  apply Units.ext
  rw [mul_one, map_mul, map_inv, Units.val_mul, twist_val, Matrix.mul_smul,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, centralPoint_val, Units.val_inv_eq_inv_val]
  rfl

/-- The rational stabilizer is cut out by the equation `det = 1`. -/
theorem mem_centralizer_iff_det (x : rationalPoints (group F)) :
    x ∈ (rationalTwist (twist F)).centralizer 1 ↔ (points F x).val.det = 1 := by
  change (rationalTwist (twist F)).conj x 1 = 1 ↔ _
  rw [conj_one, ← (points F).injective.eq_iff, map_one, ← Units.val_inj, centralPoint_val,
    Units.val_one, Units.val_inv_eq_inv_val]
  change ((points F x).val.det)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) F) = 1 ↔ _
  constructor
  · intro h
    simpa using congrArg (fun m : Matrix (Fin 2) (Fin 2) F => m 0 0) h
  · intro h
    rw [h, inv_one, one_smul]

/-- The action, pinning, twisted orbit, rational centralizer and density at one. -/
theorem pinnedGL : PinnedGLStatement := by
  intro K _ _ _ _
  refine ⟨points_twist, ?_, ?_, ?_, conj_one, ?_, mem_centralizer_iff_det, ?_⟩
  · intro x hx
    simp [twist_val, hx]
  · intro x h₁ h₂
    simp [twist_val, h₁, h₂]
  · intro b
    apply (points K).injective
    apply Units.ext
    rw [twist_val, MulEquiv.apply_symm_apply]
    have hu : (upper K b).val.det = 1 := by simp [upper, Matrix.det_fin_two]
    rw [hu, inv_one, one_smul]
  · intro x
    rw [mem_centralizer_iff_det, congr_J]
    constructor
    · intro h
      rw [h, one_smul]
    · intro h
      simpa [J] using congrArg (fun m : Matrix (Fin 2) (Fin 2) K => m 0 1) h
  · intro I _ V _ _ _ _ _ D hD C hs dV _ ω hω f x
    rw [ParabolicHeights.centralizerDensity, weightedOrbit, dite_eq_left hω, descend_mk,
      congrArg ((rationalTwist (twist K)).conj x) hD, conj_one]

end Langlands.TraceFormula.Local.PinnedGL
