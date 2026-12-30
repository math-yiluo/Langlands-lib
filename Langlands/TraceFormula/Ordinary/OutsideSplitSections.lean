import Langlands.TraceFormula.Ordinary.OutsideSplitNormOne
import Langlands.TraceFormula.Ordinary.OutsideSplitPrincipal
import Langlands.TraceFormula.Ordinary.OutsideKernelSections
import Langlands.TraceFormula.Ordinary.OutsideKernelPullback
import Langlands.Global.AdelicNormOneCanonicalTranslate

/-! # Norm-one inducing sections for the split diagonal of `SL₂` -/

noncomputable section
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open MeasureTheory MeasureTheory.Measure Langlands.Global Langlands.CompactIwasawa
open scoped CategoryTheory.MonObj CompactlySupported NNReal
open Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual.Upper
open InducingKernel

variable (F : Type) [Field F] [NumberField F]
  (C : TestCompacts F (ambientGroup F)) (hC : IsMaximalCompact C.K)

local notation "N₁" => normOneSubgroup F (group F)
local notation "G₁" => normOneSubgroup F (ambientGroup F)
local notation "ι₁" => ContinuousMonoidHom.toMonoidHom
  (mapNormOne F (group F) (ambientGroup F) (diagonal F))

theorem principalWeight_normOne (χ : HeckeCharacter F) (x : ℝ) (n : N₁) :
    principalWeight F χ x n.val = onAdeles χ n.val := by
  have h := (characterLog_eq_zero_iff F (group F) n.val).mpr n.property
  change (Real.exp (1 * heightChart F (characterLog F (group F) n.val)) : ℂ) *
    onAdeles (twist χ x) n.val = _
  rw [onAdeles_twist, h]
  simp

variable (π : UnitaryClass.{0,0} (normOneSubgroup F (group F)))
  (hπ : π ∈ Set.range (mainTerm (reductive F)).classOf)
  (x : ℝ)

local notation "χ₀" => discreteCharacter π hπ
local notation "u₀" => discreteCharacter_unitary π hπ

theorem principalWeight_action (n : N₁) (v : π.model.P.space) :
    π.model.act n v = principalWeight F χ₀ x n.val • v := by
  rw [principalWeight_normOne]
  apply Subtype.ext
  have h := discreteCharacter_action π hπ n.val v
  change π.model.ρ (canonicalNormOneProjection (reductive F) n.val) v.val = _ at h
  rw [canonicalNormOneProjection_coe] at h
  exact h

theorem ambientEquiv_diagonal (n : N₁) :
    ambientEquiv F C hC (ι₁ n) = (testChart F C hC).i n.val := by
  rw [testChart_embed]
  rfl

/-- The normalized principal series with the original discrete torus model
as inducing representation, on the norm-one group. -/
def discreteSections : InducingSections.{0,0} ι₁ π :=
  pullback (realization (testChart F C hC) (principalWeight F χ₀ x) (compactMeasure F C hC)
    (principal_shift F C hC χ₀ x u₀) (N₁).subtype π (principalWeight_action F π hπ x))
    (ambientEquiv F C hC) ι₁ (ambientEquiv_diagonal F C hC)

variable (dg : Measure (normOneSubgroup F (ambientGroup F))) [dg.IsHaarMeasure]

/-- The ratio of the norm-one Haar measure, transported to the ambient group,
to the Haar measure used in the full principal series. -/
def ambientScale : ℝ≥0 := haarScalarFactor (dg.map (ambientEquiv F C hC)) haar

theorem discreteSections_action (f : C.ordinary.space) :
    (discreteSections F C hC π hπ x).action dg (C.restrict f) =
      (ambientScale F C hC dg : ℂ) • principalOp F C hC χ₀ x u₀ f := by
  unfold discreteSections
  refine (pullback_action_haar _ _ _ _ dg haar (adelicTest C f) (C.restrict f)
    (fun _ => rfl)).trans ?_
  exact congrArg (fun A => (ambientScale F C hC dg : ℂ) • A)
    (realization_action (testChart F C hC) (principalWeight F χ₀ x) (compactMeasure F C hC)
      (principal_shift F C hC χ₀ x u₀) (N₁).subtype π (principalWeight_action F π hπ x)
      haar (adelicTest C f))

theorem discreteSections_trace (f : C.ordinary.space) :
    IsTraceClass ((discreteSections F C hC π hπ x).action dg (C.restrict f)) ∧
    operatorTrace ((discreteSections F C hC π hπ x).action dg (C.restrict f)) =
      (ambientScale F C hC dg : ℂ) * testTransform χ₀
        ((testChart F C hC).ordinaryChart.constantTerm haar haar 1 (adelicTest C f)) x := by
  have ht := (principalOp_trace F C hC χ₀ x u₀ f).1
  rw [discreteSections_action]
  exact ⟨isTraceClass_smul _ _ ht, (operatorTrace_smul _ _ ht).trans
    (congrArg _ (principalOp_character F C hC χ₀ x u₀ f))⟩

theorem discreteSections_traceClass (f : C.normOne) :
    IsTraceClass ((discreteSections F C hC π hπ x).action dg f.val) := by
  obtain ⟨a, rfl⟩ := C.toNormOne_surjective f
  exact (discreteSections_trace F C hC π hπ x dg a).1

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual.Upper
