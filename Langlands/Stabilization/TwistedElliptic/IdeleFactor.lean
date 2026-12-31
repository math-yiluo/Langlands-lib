import Langlands.Stabilization.TwistedElliptic.NormExtension
import Langlands.Endoscopy.Rigid.Global.CompactIdeleImage
import Langlands.Global.PositiveRealIdeles
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # The norm-one compact factor of the idèle class group -/

noncomputable section

open scoped NNReal

namespace Langlands.Stabilization.TwistedElliptic.TorusClass

open Langlands.Global Langlands.Global.IdeleAbsoluteValue

set_option autoImplicit false

universe u

private def root (n : ℕ) : ℝ≥0ˣ →ₜ* ℝ≥0ˣ where
  toMonoidHom := Units.map (NNReal.rpowMonoidHom ((n : ℝ)⁻¹))
  continuous_toFun := Units.isEmbedding_val₀.continuous_iff.mpr <|
    (NNReal.continuous_rpow_const (inv_nonneg.mpr (Nat.cast_nonneg n))).comp Units.continuous_val

private theorem root_pow {n : ℕ} (hn : n ≠ 0) (t : ℝ≥0ˣ) : root n t ^ n = t := by
  apply Units.ext
  exact NNReal.rpow_inv_natCast_pow (t : ℝ≥0) hn

variable (E : Type u) [Field E] [NumberField E]

/-- A section of the normalized absolute value, supported at infinity. -/
def scalarClass : ℝ≥0ˣ →ₜ* IdeleClasses E :=
  (ideleClassMap E).comp ((PositiveRealIdeles.full E).comp (root (Module.finrank ℚ E)))

theorem scalarClass_value (t : ℝ≥0ˣ) : ideleClass E (scalarClass E t) = t := by
  change ideleClass E (ideleClassMap E (PositiveRealIdeles.full E (root (Module.finrank ℚ E) t))) = _
  rw [ideleClass_class, PositiveRealIdeles.absoluteValue_full, root_pow (Module.finrank_pos.ne')]

private theorem compact_le (J : Subgroup (IdeleClasses E)) (hJ : IsCompact (J : Set (IdeleClasses E))) :
    J ≤ (ideleClass E).toMonoidHom.ker := by
  obtain ⟨y,hy,hm⟩ := hJ.exists_isMaxOn ⟨1,J.one_mem⟩
    (Units.continuous_val.comp (ideleClass E).continuous).continuousOn
  have h (x : IdeleClasses E) (hx : x ∈ J) : ideleClass E x ≤ 1 := by
    have hxy : ideleClass E (x * y) ≤ ideleClass E y := hm (J.mul_mem hx hy)
    rw [map_mul] at hxy
    exact (mul_le_mul_iff_left (ideleClass E y)).mp (by simpa using hxy)
  intro x hx
  change ideleClass E x = 1
  have hi := h _ (J.inv_mem hx)
  rw [map_inv,inv_le_one'] at hi
  exact le_antisymm (h x hx) hi

private def normalize : IdeleClasses E →ₜ* IdeleClasses E where
  toFun x := x / scalarClass E (ideleClass E x)
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul, map_mul]
    exact (div_mul_div_comm x (scalarClass E (ideleClass E x)) y
      (scalarClass E (ideleClass E y))).symm
  continuous_toFun := continuous_id.div' ((scalarClass E).continuous.comp (ideleClass E).continuous)

private theorem normalize_mem (x : IdeleClasses E) :
    normalize E x ∈ (ideleClass E).toMonoidHom.ker := by
  change ideleClass E (x / scalarClass E (ideleClass E x)) = 1
  rw [map_div, scalarClass_value, div_self']

/-- The maximal compact subgroup is the kernel of the idèle class modulus.
Division modulo this subgroup uses the archimedean section. -/
def ideleFactor : CompactFactor (IdeleClasses E) where
  K := (ideleClass E).toMonoidHom.ker
  compact := NormOneIdeleClass.isCompact_ker_ideleClass E
  contains := compact_le E
  retract :=
    { toMonoidHom := (normalize E).toMonoidHom.codRestrict _ (normalize_mem E)
      continuous_toFun := (normalize E).continuous.subtype_mk _ }
  retract_mem x := by
    apply Subtype.ext
    change x.val / scalarClass E (ideleClass E x.val) = x.val
    rw [show ideleClass E x.val = 1 from x.property, map_one, div_one]
  saturated := by
    intro n hn x hx
    change ideleClass E (x ^ n) = 1 at hx
    rw [map_pow] at hx
    change ideleClass E x = 1
    apply Units.ext
    apply (pow_left_inj₀ zero_le zero_le hn).mp
    exact congrArg Units.val (hx.trans (one_pow n).symm)
  divide n _ := (scalarClass E).comp ((root n).comp (ideleClass E))
  divide_mem n hn x := by
    change ideleClass E (x / scalarClass E (root n (ideleClass E x)) ^ n) = 1
    rw [map_div, map_pow, scalarClass_value, root_pow hn, div_self']

theorem ideleClasses_sigmaCompact : SigmaCompactSpace (IdeleClasses E) := by
  let K := (ideleFactor E).K
  have : CompactSpace K := isCompact_iff_compactSpace.mp (ideleFactor E).compact
  have : SigmaCompactSpace ℝ≥0ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  have : SigmaCompactSpace ℝ≥0ˣ := Units.isClosedEmbedding_embedProduct.sigmaCompactSpace
  let f := fun p : K × ℝ≥0ˣ => p.1.val * scalarClass E p.2
  have hf : Continuous f := (continuous_subtype_val.comp continuous_fst).mul
    ((scalarClass E).continuous.comp continuous_snd)
  have hs : Function.Surjective f := by
    intro x
    refine ⟨(⟨normalize E x,normalize_mem E x⟩,ideleClass E x), ?_⟩
    exact div_mul_cancel x (scalarClass E (ideleClass E x))
  apply isSigmaCompact_univ_iff.mp
  rw [← hs.range_eq]
  exact isSigmaCompact_range hf

end Langlands.Stabilization.TwistedElliptic.TorusClass
