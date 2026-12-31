import Langlands.TraceFormula.Ordinary.OutsideSplitEntryTest
import Langlands.TraceFormula.Ordinary.OutsideSplitCompression

/-! # Rapid decay of split induced matrix entries on the real parameter line -/

noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

open MeasureTheory Langlands.Global Langlands.CompactIwasawa
open scoped CompactlySupported InnerProductSpace
open Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary.OutsideRatios

/-- Measurable functions with a bound of every polynomial decay order. -/
def rapidScalars : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | Measurable f ∧ ∀ n : ℕ, ∃ c : ℝ, ∀ t, ‖f t‖ * (1 + ‖t‖) ^ n ≤ c}
  zero_mem' := ⟨measurable_const, fun _ => ⟨0, by simp⟩⟩
  add_mem' := by
    rintro f g ⟨mf,hf⟩ ⟨mg,hg⟩
    refine ⟨mf.add mg, fun n => ?_⟩
    obtain ⟨c,hc⟩ := hf n
    obtain ⟨d,hd⟩ := hg n
    refine ⟨c + d, fun t => ?_⟩
    rw [Pi.add_apply]
    apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans
    rw [add_mul]
    exact add_le_add (hc t) (hd t)
  smul_mem' := by
    rintro z f ⟨mf,hf⟩
    refine ⟨measurable_const.smul mf, fun n => ?_⟩
    obtain ⟨c,hc⟩ := hf n
    refine ⟨‖z‖ * c, fun t => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hc t) (norm_nonneg _)

theorem mem_rapidScalars {f : ℝ → ℂ} : f ∈ rapidScalars ↔
    Measurable f ∧ ∀ n : ℕ, ∃ c : ℝ, ∀ t, ‖f t‖ * (1 + ‖t‖) ^ n ≤ c := Iff.rfl

namespace SplitDual
open scoped CategoryTheory.MonObj

variable {F : Type} [Field F] [NumberField F]
  (π : UnitaryClass.{0,0} (normOneSubgroup F (group F)))
  (hπ : π ∈ Set.range (mainTerm (reductive F)).classOf)

local notation "A₀" => AdelicGroupPoints F (group F)
local notation "χ₀" => discreteCharacter π hπ

theorem testTransform_rapid (a : C_c(A₀, ℂ)) (ha : IsAdelicSmoothFunction F (group F) a) :
    testTransform χ₀ a ∈ rapidScalars := by
  have hm := bounded_discreteCharacter π hπ
  rw [mem_rapidScalars, show testTransform χ₀ a =
    heightPairing (heightChart F) a (onAdeles χ₀) ∘ frequency from funext (testTransform_eq χ₀ a)]
  refine ⟨(measurable_heightPairing (heightChart F) ha.1 hm.1).comp
    (by unfold frequency; fun_prop), fun n => ?_⟩
  obtain ⟨c,hc⟩ := heightPairing_decay (heightChart F) (reductive F)
    (reductive F).smoothDimension_spec ha a.hasCompactSupport n
  refine ⟨c * (2 * Real.pi) ^ n, fun t => ?_⟩
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (frequency_bound t) n)
    (norm_nonneg _)).trans
  rw [mul_pow, mul_comm ((2 * Real.pi) ^ n), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc _ hm (frequency t)) (by positivity)

end SplitDual

namespace SplitDual.Upper
open scoped CategoryTheory.MonObj

variable (F : Type) [Field F] [NumberField F]
  (C : TestCompacts F (ambientGroup F)) (hC : IsMaximalCompact C.K)
  (π : UnitaryClass.{0,0} (normOneSubgroup F (group F)))
  (hπ : π ∈ Set.range (mainTerm (reductive F)).classOf)
  (dg : Measure (normOneSubgroup F (ambientGroup F))) [dg.IsHaarMeasure]
  (f : C.normOne)

local notation "χ₀" => discreteCharacter π hπ
local notation "E₀" => principalSpace F C hC χ₀ 0
local notation "dk" => compactMeasure F C hC

theorem normalizedOp_entry_rapid (a : C.ordinary.space) (u v : Lp ℂ 2 dk) :
    (fun x => ⟪u, normalizedOp F C hC a χ₀ x v⟫_ℂ) ∈ rapidScalars :=
  normalizedOp_entry_mem F C hC a χ₀ rapidScalars (testTransform_rapid π hπ) u v

theorem fixedSectionsOp_entry_rapid (u v : E₀) :
    (fun x => ⟪u, fixedSectionsOp F C hC x π hπ dg f v⟫_ℂ) ∈ rapidScalars := by
  obtain ⟨a, rfl⟩ := C.toNormOne_surjective f
  have he : (fun x => ⟪u, fixedSectionsOp F C hC x π hπ dg (C.toNormOne a) v⟫_ℂ) =
      (ambientScale F C hC dg : ℂ) • (fun x => ⟪u.val, normalizedOp F C hC a χ₀ x v.val⟫_ℂ) := by
    funext x
    change ⟪u.val, (fixedSectionsOp F C hC x π hπ dg (C.toNormOne a) v).val⟫_ℂ = _
    rw [fixedSectionsOp_val, inner_smul_right]
    rfl
  rw [he]
  exact rapidScalars.smul_mem _ (normalizedOp_entry_rapid F C hC π hπ a u.val v.val)

private theorem pull_inner {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (e : H ≃ₗᵢ[ℂ] E)
    (A : H →L[ℂ] H) (u v : E) :
    ⟪e.symm u, A (e.symm v)⟫_ℂ = ⟪u, isometryConj e A v⟫_ℂ := by
  rw [← e.inner_map_map, e.apply_symm_apply]
  rfl

local notation "b₀" => sectionBasis F C hC π hπ dg f

theorem twistedBasis_entry_rapid (i j : (b₀).Index) :
    (fun x => ⟪twistedBasis F C hC π hπ dg f x i,
      (discreteSections F C hC π hπ x).action dg f.val
        (twistedBasis F C hC π hπ dg f x j)⟫_ℂ) ∈ rapidScalars := by
  refine Eq.mpr (congrArg (fun g => g ∈ rapidScalars) (funext fun x =>
    pull_inner (changeTwist F C hC χ₀ x 0) ((discreteSections F C hC π hπ x).action dg f.val)
      ((b₀).basis i) ((b₀).basis j))) ?_
  exact fixedSectionsOp_entry_rapid F C hC π hπ dg f ((b₀).basis i) ((b₀).basis j)

end SplitDual.Upper
end Langlands.TraceFormula.Ordinary.OutsideRatios
