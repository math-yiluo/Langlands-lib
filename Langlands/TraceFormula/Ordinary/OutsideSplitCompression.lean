import Langlands.TraceFormula.Ordinary.OutsideSplitBlock
import Langlands.TraceFormula.Ordinary.AdaptedSectionBasis
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Common finite matrix indices for the split induced test -/

noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

open MeasureTheory Langlands.Global Langlands.CompactIwasawa InnerProductSpace
open scoped CategoryTheory.MonObj InnerProductSpace ENNReal
open Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open BlockWeight

namespace InducingKernel

variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem project_action {V : Submodule ℂ E} (b : AdaptedBasis V) (e : H ≃ₗᵢ[ℂ] E)
    (A : H →L[ℂ] H) (h : ∀ v, isometryConj e A v ∈ V ∧ (isometryConj e A).adjoint v ∈ V) :
    project b.block (b.pull e) ∘L A = A ∧ A ∘L project b.block (b.pull e) = A := by
  refine ⟨b.left e A (fun v => ?_), b.right e A (fun v => ?_)⟩
  · simpa only [isometryConj_apply] using (h (e v)).1
  · simpa only [adjoint_isometryConj, isometryConj_apply] using (h (e v)).2

/-- Matrix expansion with both indices in the fixed test block. -/
theorem trace_on_block {ι₁ : Type} (s : Finset ι₁) (b : HilbertBasis ι₁ ℂ H)
    (A R : H →L[ℂ] H) (ht : IsTraceClass A)
    (hp : project s b ∘L A = A ∧ A ∘L project s b = A) :
    operatorTrace (R ∘L A) = ∑ i ∈ s, ∑ j ∈ s,
      ⟪b j, A (b i)⟫_ℂ * ⟪b i, R (b j)⟫_ℂ := by
  rw [(operatorTraceBasis H _ ι₁ b (isTraceClass_postcomp A R ht)).2, traceIn,
    tsum_eq_sum (s := s)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have he := DFunLike.congr_fun hp.1 (b i)
    rw [ContinuousLinearMap.comp_apply] at he ⊢
    conv_lhs => rw [← he]
    simp only [project, _root_.sum_apply, rankOne_apply, map_sum, map_smul,
      inner_sum, inner_smul_right]
  · intro i hi
    have hz : project s b (b i) = 0 := by
      simp only [project, _root_.sum_apply, rankOne_apply]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [b.orthonormal.2 (show j ≠ i from fun h => hi (h ▸ hj)), zero_smul]
    have he := DFunLike.congr_fun hp.2 (b i)
    rw [ContinuousLinearMap.comp_apply, hz, map_zero] at he
    rw [ContinuousLinearMap.comp_apply, ← he, map_zero, inner_zero_right]

end InducingKernel

namespace SplitDual.Upper
open InducingKernel

variable (F : Type) [Field F] [NumberField F]
  (C : TestCompacts F (ambientGroup F)) (hC : IsMaximalCompact C.K)
  (π : UnitaryClass.{0,0} (normOneSubgroup F (group F)))
  (hπ : π ∈ Set.range (mainTerm (reductive F)).classOf)
  (dg : Measure (normOneSubgroup F (ambientGroup F))) [dg.IsHaarMeasure]
  (f : C.normOne)

local notation "χ₀" => discreteCharacter π hπ

theorem principalSpace_separable (χ : HeckeCharacter F) (x : ℝ) :
    TopologicalSpace.SeparableSpace (principalSpace F C hC χ x) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology (Lp ℂ 2 (compactMeasure F C hC)) := inferInstance
  infer_instance

/-- One adapted basis at zero, chosen before varying the real parameter. -/
def sectionBasis : AdaptedBasis (fixedSectionsOp_block F C hC π hπ dg f).choose := by
  have := principalSpace_separable F C hC χ₀ 0
  have := (fixedSectionsOp_block F C hC π hπ dg f).choose_spec.1
  exact Classical.choice (AdaptedBasis.exists_basis _)

local notation "b₀" => sectionBasis F C hC π hπ dg f
variable (x : ℝ)
local notation "R₀" => discreteSections F C hC π hπ x
local notation "A₀" => InducingSections.action R₀ dg (Subtype.val f)

/-- The pullback to the inducing sections, with fixed index type and block. -/
def twistedBasis : HilbertBasis (b₀).Index ℂ (R₀).E :=
  (b₀).pull (changeTwist F C hC χ₀ x 0)

local notation "bₓ" => twistedBasis F C hC π hπ dg f x

theorem twistedBasis_project :
    BlockWeight.project (b₀).block bₓ ∘L A₀ = A₀ ∧ A₀ ∘L BlockWeight.project (b₀).block bₓ = A₀ :=
  project_action b₀ (changeTwist F C hC χ₀ x 0) A₀
    ((fixedSectionsOp_block F C hC π hπ dg f).choose_spec.2 x)

theorem discreteSections_weightedTrace (W : (R₀).E →L[ℂ] (R₀).E) :
    operatorTrace (W ∘L A₀) = ∑ i ∈ (b₀).block, ∑ j ∈ (b₀).block,
      ⟪bₓ j, A₀ (bₓ i)⟫_ℂ * ⟪bₓ i, W (bₓ j)⟫_ℂ :=
  trace_on_block (b₀).block bₓ A₀ W (discreteSections_traceClass F C hC π hπ x dg f)
    (twistedBasis_project F C hC π hπ dg f x)

end SplitDual.Upper
end Langlands.TraceFormula.Ordinary.OutsideRatios
