import Langlands.TraceFormula.Ordinary.OutsideKernelTwist
import Langlands.TraceFormula.Ordinary.OutsideSplitSections
import Langlands.Analysis.OperatorTraceIsometry

/-! # A common compact picture for the diagonal principal series -/

noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

open MeasureTheory Langlands.Global Langlands.CompactIwasawa
open scoped CategoryTheory.MonObj
open Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual.Upper
open InducingKernel

variable (F : Type) [Field F] [NumberField F]
  (C : TestCompacts F (ambientGroup F)) (hC : IsMaximalCompact C.K)
  (χ : HeckeCharacter F) (x y : ℝ)

local notation "I₀" => testChart F C hC
local notation "dk" => compactMeasure F C hC

theorem principalWeight_one : principalWeight F χ x 1 = 1 :=
  (principalWeight_normOne F χ x 1).trans (map_one (onAdeles χ))

theorem common_picture :
    picture I₀ (principalWeight F χ x) dk = picture I₀ (principalWeight F χ y) dk := by
  refine picture_eq I₀ dk _ _ (principalWeight_mul F χ x) (principalWeight_mul F χ y)
    (principalWeight_one F χ x) (principalWeight_one F χ y) ?_
  intro m hm
  let n : normOneSubgroup F (group F) := ⟨m,
    compactSubgroup_le_normOneSubgroup F _ _ (compactLevi_compact I₀) hm⟩
  exact (principalWeight_normOne F χ x n).trans (principalWeight_normOne F χ y n).symm

/-- The identity on compact restrictions, viewed at two twist parameters. -/
def changeTwist : principalSpace F C hC χ x ≃ₗᵢ[ℂ] principalSpace F C hC χ y :=
  LinearIsometryEquiv.ofEq _ _ (common_picture F C hC χ x y)

theorem changeTwist_val (v : principalSpace F C hC χ x) :
    (changeTwist F C hC χ x y v).val = v.val := rfl

theorem principalOp_val (hu : χ.IsUnitary) (a : C.ordinary.space)
    (v : principalSpace F C hC χ x) :
    (principalOp F C hC χ x hu a v).val = normalizedOp F C hC a χ x v.val := by
  unfold principalOp
  rw [integrated_eq _ _ _ _ _ _ Measure.haar (unipotentMeasure F C hC)
    (iwasawa F C hC) (principalWeight_mul F χ x)]
  exact sectionOperator_apply I₀ _ dk (adelicTest C a) Measure.haar (unipotentMeasure F C hC)
    (principalWeight_mul F χ x) v

variable (π : UnitaryClass.{0,0} (normOneSubgroup F (group F)))
  (hπ : π ∈ Set.range (mainTerm (reductive F)).classOf)
  (dg : Measure (normOneSubgroup F (ambientGroup F))) [dg.IsHaarMeasure]

local notation "χ₀" => discreteCharacter π hπ
local notation "R₀" => discreteSections F C hC π hπ x

/-- Transport the norm-one test action at `x` to the compact space at zero. -/
def fixedSectionsOp (f : C.normOne) :
    principalSpace F C hC χ₀ 0 →L[ℂ] principalSpace F C hC χ₀ 0 :=
  isometryConj (changeTwist F C hC χ₀ x 0) ((R₀).action dg f.val)

theorem fixedSectionsOp_val (a : C.ordinary.space) (v : principalSpace F C hC χ₀ 0) :
    (fixedSectionsOp F C hC x π hπ dg (C.toNormOne a) v).val =
      (ambientScale F C hC dg : ℂ) • normalizedOp F C hC a χ₀ x v.val := by
  let u := (changeTwist F C hC χ₀ x 0).symm v
  have h := congrArg (fun T => T u) (discreteSections_action F C hC π hπ x dg a)
  refine (congrArg (fun z : principalSpace F C hC χ₀ x => z.val) h).trans ?_
  exact congrArg (fun z => (ambientScale F C hC dg : ℂ) • z)
    (principalOp_val F C hC χ₀ x (discreteCharacter_unitary π hπ) a u)

theorem fixedSectionsOp_trace (f : C.normOne) :
    IsTraceClass (fixedSectionsOp F C hC x π hπ dg f) ∧
      operatorTrace (fixedSectionsOp F C hC x π hπ dg f) = operatorTrace ((R₀).action dg f.val) := by
  have h := discreteSections_traceClass F C hC π hπ x dg f
  exact ⟨isTraceClass_isometryConj (changeTwist F C hC χ₀ x 0) _ h,
    operatorTrace_isometryConj (changeTwist F C hC χ₀ x 0) _ h⟩

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual.Upper
