import Langlands.TraceFormula.Ordinary.OutsideSplitModulus
import Langlands.Global.AdelicGroupNormOneFunctorial

/-! # Vanishing of the character logarithm on adelic `SL₂` -/

noncomputable section

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.CompactIwasawa Langlands.Automorphic.GroupSchemeFunctions
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual.Upper

variable (F : Type) [Field F] [NumberField F]
local notation "G₀" => AdelicGroupPoints F (ambientGroup F)
local notation "M₀" => AdelicGroupPoints F (group F)
local notation "H" => characterLog F (ambientGroup F)

private theorem exists_reverse (m : M₀) :
    ∃ w : G₀, w * embed F m = (embed F m)⁻¹ * w := by
  let a : Matrix.SpecialLinearGroup (Fin 2) (Adeles F) :=
    ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩
  refine ⟨(matrix F).symm a, ?_⟩
  apply (matrix F).injective
  rw [← map_inv, map_mul, map_mul, MulEquiv.apply_symm_apply]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, matrix_embed,
    matrix_embed, map_inv, inv_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a, Matrix.mul_apply, Fin.sum_univ_two]

theorem log_diagonal (m : M₀) : H (embed F m) = 0 := by
  obtain ⟨w, hw⟩ := exists_reverse F m
  have he := congrArg H hw
  rw [characterLog_mul, characterLog_mul] at he
  have hi := characterLog_mul F (ambientGroup F) (embed F m)⁻¹ (embed F m)
  rw [inv_mul_cancel, characterLog_one] at hi
  apply AddMonoidHom.ext
  intro χ
  have he' := DFunLike.congr_fun he χ
  have hi' := DFunLike.congr_fun hi χ
  change H w χ + H (embed F m) χ = H (embed F m)⁻¹ χ + H w χ at he'
  change 0 = H (embed F m)⁻¹ χ + H (embed F m) χ at hi'
  change H (embed F m) χ = 0
  linarith

private theorem exists_dilation (u : G₀) (hu : u ∈ radical F) :
    ∃ d : G₀, d * u = (u * u) * (u * u) * d := by
  have h2 : IsUnit (2 : Adeles F) := by
    have h := (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : F) ≠ 0)).map (algebraMap F (Adeles F))
    rw [map_ofNat] at h
    exact h
  obtain ⟨m, hm⟩ := (adelicCoordinate F).surjective h2.unit
  refine ⟨embed F m, ?_⟩
  rw [← mul_inv_eq_iff_eq_mul]
  have h := (radical F).mul_mem hu hu
  rw [← unipotent_entry F (normal_radical F m u hu), ← unipotent_entry F ((radical F).mul_mem h h),
    entry_conj, hm, Units.val_pow_eq_pow_val, IsUnit.unit_spec,
    entry_radical_mul F h h, entry_radical_mul F hu hu]
  congr 1
  ring

theorem log_radical (u : G₀) (hu : u ∈ radical F) : H u = 0 := by
  obtain ⟨d, hd⟩ := exists_dilation F u hu
  have he := congrArg H hd
  simp only [characterLog_mul] at he
  apply AddMonoidHom.ext
  intro χ
  have he' := DFunLike.congr_fun he χ
  change H d χ + H u χ = H u χ + H u χ + (H u χ + H u χ) + H d χ at he'
  change H u χ = 0
  linarith

variable (C : TestCompacts F (ambientGroup F)) (hC : IsMaximalCompact C.K)

include hC in
theorem log_ambient (g : G₀) : H g = 0 := by
  obtain ⟨m, u, hu, k, hk, rfl⟩ := (testChart F C hC).factor g
  rw [testChart_radical] at hu
  rw [testChart_embed, characterLog_mul, characterLog_mul, log_diagonal, log_radical F u hu,
    characterLog_eq_zero_on_compactSubgroup F _ _ (testChart F C hC).compact hk, add_zero, add_zero]

include hC in
theorem ambient_mem (g : G₀) : g ∈ normOneSubgroup F (ambientGroup F) :=
  (characterLog_eq_zero_iff F _ _).mp (log_ambient F C hC g)

/-- The norm-one inclusion of adelic `SL₂` as an isomorphism. -/
def ambientEquiv : normOneSubgroup F (ambientGroup F) ≃ₜ* G₀ where
  toFun g := g.val
  invFun g := ⟨g, ambient_mem F C hC g⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual.Upper
