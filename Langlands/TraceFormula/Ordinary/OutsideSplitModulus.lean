import Langlands.TraceFormula.Ordinary.OutsideSplitBorel
import Langlands.Global.AdeleQuotientCompactProof
import Langlands.Global.RankinSelberg.AdelicDiagonalUnipotentModulus
import Langlands.HarmonicAnalysis.GradedTriangularModulus

/-! # Haar modulus of the diagonal action on the adelic upper radical -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Endoscopy Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual.Upper

open Local.ConstantTerm

variable (F : Type) [Field F] [NumberField F]

local notation "G₀" => AdelicGroupPoints F (ambientGroup F)
local notation "M₀" => AdelicGroupPoints F (group F)

/-- The upper unipotent with prescribed upper right entry. -/
def unipotent (x : Adeles F) : G₀ :=
  (matrix F).symm ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩

theorem matrix_unipotent (x : Adeles F) :
    (matrix F (unipotent F x)).val = !![1, x; 0, 1] := by
  exact congrArg (fun g : Matrix.SpecialLinearGroup (Fin 2) (Adeles F) => g.val)
    ((matrix F).apply_symm_apply ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩)

theorem continuous_unipotent : Continuous (unipotent F) := by
  have h : Continuous (matrix F).symm :=
    SpecialLinear.continuous_affinePointsEquiv_symm (Fin 2) (CommRingCat.of F)
      (CommAlgCat.of F (Adeles F))
  unfold unipotent
  apply h.comp
  refine continuous_induced_rng.mpr ?_
  change Continuous (fun x : Adeles F => !![1, x; 0, 1])
  apply _root_.continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem unipotent_mem (x : Adeles F) : unipotent F x ∈ radical F := by
  change entry F 1 0 _ = 0 ∧ entry F 0 0 _ = 1
  simp only [entry, matrix_unipotent]
  exact ⟨rfl, rfl⟩

theorem unipotent_entry {g : G₀} (hg : g ∈ radical F) :
    unipotent F (entry F 0 1 g) = g := by
  have hd := entry_det F hg.1
  rw [hg.2, one_mul] at hd
  apply (matrix F).injective
  apply Subtype.ext
  rw [matrix_unipotent]
  ext i j
  fin_cases i <;> fin_cases j
  · exact hg.2.symm
  · rfl
  · exact hg.1.symm
  · exact hd.symm

theorem entry_radical_mul {u v : G₀} (hu : u ∈ radical F) (hv : v ∈ radical F) :
    entry F 0 1 (u * v) = entry F 0 1 u + entry F 0 1 v := by
  have hd := entry_det F hv.1
  rw [hv.2, one_mul] at hd
  rw [entry_mul, hu.2, hd, mul_one, one_mul, add_comm]

theorem entry_conj (m : M₀) (u : G₀) :
    entry F 0 1 (embed F m * u * (embed F m)⁻¹) =
      (↑(adelicCoordinate F m ^ 2) : Adeles F) * entry F 0 1 u := by
  rw [← map_inv]
  simp only [entry_mul]
  unfold entry
  rw [matrix_embed, matrix_embed, map_inv, inv_inv, Units.val_pow_eq_pow_val]
  simp
  ring

variable (I : Local.ConstantTerm.IwasawaChart (AdelicGroupPoints F (ambientGroup F))
  (AdelicGroupPoints F (group F)))
variable (hi : I.i = embed F) (hU : I.U = radical F)

/-- Upper right entry as a global coordinate on the radical of a diagonal chart. -/
def radicalCoordinate : I.U ≃ₜ Adeles F where
  toFun u := entry F 0 1 u.val
  invFun x := ⟨unipotent F x, hU.symm ▸ unipotent_mem F x⟩
  left_inv u := Subtype.ext (unipotent_entry F (hU ▸ u.property))
  right_inv x := by
    change (matrix F (unipotent F x)).val 0 1 = x
    rw [matrix_unipotent]
    rfl
  continuous_toFun := (continuous_entry F 0 1).comp continuous_subtype_val
  continuous_invFun := (continuous_unipotent F).subtype_mk _

theorem radicalCoordinate_mul (u v : I.U) :
    radicalCoordinate F I hU (u * v) =
      radicalCoordinate F I hU u + radicalCoordinate F I hU v :=
  entry_radical_mul F (hU ▸ u.property) (hU ▸ v.property)

include hi in
theorem radicalCoordinate_adU (m : M₀) (u : I.U) :
    radicalCoordinate F I hU (I.ordinaryChart.adU m u) =
      ContinuousAddEquiv.mulLeft (adelicCoordinate F m ^ 2) (radicalCoordinate F I hU u) := by
  have had : (TwistedSpace.ordinary G₀).ad (I.i m) u.val = I.i m * u.val * (I.i m)⁻¹ := by
    change ((TwistedSpace.ordinary G₀).chart (I.i m)).symm (I.i m * u.val) = _
    rw [Equiv.symm_apply_eq]
    change I.i m * u.val = I.i m * u.val * (I.i m)⁻¹ * I.i m
    group
  change entry F 0 1 ((TwistedSpace.ordinary G₀).ad (I.i m) u.val) = _
  rw [had, hi]
  exact entry_conj F m u.val

private local instance : LocallyCompactSpace (Adeles F) := adeles_locallyCompactSpace F
private local instance : SecondCountableTopology (Adeles F) := adeles_secondCountableTopology F
private local instance : MeasurableSpace (Adeles F) := _root_.borel _
private local instance : BorelSpace (Adeles F) := ⟨rfl⟩

include hi hU in
theorem modulus_eq (m : M₀) :
    I.ordinaryChart.modulus m = (IdeleAbsoluteValue.full F (adelicCoordinate F m) : ℝ≥0) ^ 2 := by
  let e : Adeles F ≃ₜ+ (Unit → Adeles F) :=
    { toFun := fun x _ => x
      invFun := fun x => x ()
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      continuous_toFun := continuous_pi fun _ => continuous_id
      continuous_invFun := continuous_apply () }
  let := compactSpace_adeleQuotient F
  have h := mulEquivHaarChar_eq_addEquivAddHaarChar_of_triangular
    (X := fun _ : Unit => Adeles F) e (fun _ => 0) (radicalCoordinate F I hU)
    (by
      intro g i v w _
      change radicalCoordinate F I hU (g * _) - v = radicalCoordinate F I hU (g * _) - w
      rw [radicalCoordinate_mul, radicalCoordinate_mul, Homeomorph.apply_symm_apply,
        Homeomorph.apply_symm_apply, add_sub_cancel_right, add_sub_cancel_right])
    (I.ordinaryChart.adU m) (ContinuousAddEquiv.mulLeft (adelicCoordinate F m ^ 2))
    (radicalCoordinate_adU F I hi hU m)
  rw [RankinSelbergGlobal.AdelicDiagonalUnipotentModulus.addEquivAddHaarChar_mulLeft_eq_full,
    map_pow, Units.val_pow_eq_pow_val] at h
  exact h

include hi hU in
theorem density_eq_sqrt (m : M₀) :
    density F m = (NNReal.sqrt (I.ordinaryChart.modulus m) : ℂ) := by
  rw [density_eq, modulus_eq F I hi hU, NNReal.sqrt_sq]

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual.Upper
