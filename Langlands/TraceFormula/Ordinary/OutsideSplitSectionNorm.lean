import Langlands.TraceFormula.Ordinary.OutsideSplitSections
import Langlands.TraceFormula.Ordinary.SectionNorm

/-! # Compact restriction measure for the split inducing sections -/

noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 2200000

open MeasureTheory Langlands.Global Langlands.CompactIwasawa
open Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.Ordinary.OutsideRatios

namespace InducingKernel

universe v w

/-- Realize the norm on a compact set where evaluation is scalar times a unit vector. -/
theorem sectionNorm_of_scalar {N H K : Type} [Group N] [Group H]
    [TopologicalSpace N] [TopologicalSpace H] [MeasurableSpace H]
    [TopologicalSpace K] [CompactSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K]
    {i : N →* H} {π : UnitaryClass.{0,w} N} (R : InducingSections.{v,w} i π)
    (dk : Measure K) [IsFiniteMeasure dk] (j : K → H) (hj : MeasurableEmbedding j)
    (φ : R.sections → C(K, ℂ)) (he : ∀ v k, R.eval v (j k) = φ v k • π.model.P.point)
    (hn : ∀ v, ‖ContinuousMap.toLp 2 dk ℂ (φ v)‖ = ‖v.val‖) :
    R.SectionNorm (dk.map j) := by
  have hc (v : R.sections) : Continuous (R.eval v ∘ j) := by
    rw [show R.eval v ∘ j = fun k => φ v k • π.model.P.point from funext (he v)]
    exact (φ v).continuous.smul continuous_const
  refine ⟨fun v => hj.memLp_map_measure_iff.mpr ?_, fun v => ?_⟩
  · exact ContinuousMap.memLp (p := 2) (μ := dk) ℂ ⟨_, hc v⟩
  · rw [Lp.norm_toLp, hj.eLpNorm_map_measure, ← hn, Lp.norm_def,
      eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := 2) (μ := dk) (𝕜 := ℂ) (φ v))]
    apply congrArg ENNReal.toReal
    refine eLpNorm_congr_norm_ae (hc v).aestronglyMeasurable
      (φ v).continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun k => ?_)
    rw [Function.comp_apply, he, norm_smul, π.model.P.norm_point, mul_one]

open Local.ConstantTerm

theorem norm_recover {G M : Type} [Group G] [TopologicalSpace G]
    [Group M] [TopologicalSpace M] (I : IwasawaChart G M) (w : C(M, ℂ))
    [MeasurableSpace G] [BorelSpace G] (dk : Measure I.K) [IsFiniteMeasure dk]
    [dk.IsOpenPosMeasure] (v : (embedSection I w dk).range) :
    ‖ContinuousMap.toLp 2 dk ℂ ((recover I w dk v).val.comp
      ⟨Subtype.val, continuous_subtype_val⟩)‖ = ‖v.val‖ :=
  congrArg (fun z : picture I w dk => ‖z‖) (embed_recover I w dk v)

end InducingKernel

namespace SplitDual.Upper
open InducingKernel
open scoped CategoryTheory.MonObj

variable (F : Type) [Field F] [NumberField F]
  (C : TestCompacts F (ambientGroup F)) (hC : IsMaximalCompact C.K)

local notation "G₁" => normOneSubgroup F (ambientGroup F)
local notation "I₀" => testChart F C hC
local notation "dk" => compactMeasure F C hC

/-- Include the compact subgroup of the chart in the norm-one group. -/
def sectionPoint (k : (I₀).K) : G₁ := (ambientEquiv F C hC).symm k.val

theorem sectionPoint_embedding : MeasurableEmbedding (sectionPoint F C hC) := by
  have hc : Continuous (sectionPoint F C hC) :=
    (ambientEquiv F C hC).symm.continuous.comp continuous_subtype_val
  exact (hc.isClosedEmbedding (fun _ _ h => Subtype.ext
    ((ambientEquiv F C hC).symm.injective h))).measurableEmbedding

/-- One probability measure on the norm-one group for all inducing characters. -/
def sectionMeasure : Measure G₁ := (dk).map (sectionPoint F C hC)

instance sectionMeasure_probability : IsProbabilityMeasure (sectionMeasure F C hC) := by
  unfold sectionMeasure
  infer_instance

theorem sectionMeasure_ae : ∀ᵐ g ∂sectionMeasure F C hC, g ∈ Set.range (sectionPoint F C hC) :=
  (sectionPoint_embedding F C hC).ae_map_iff.mpr
    (Filter.Eventually.of_forall fun k => Set.mem_range_self k)

variable (π : UnitaryClass.{0,0} (normOneSubgroup F (group F)))
  (hπ : π ∈ Set.range (mainTerm (reductive F)).classOf) (x : ℝ)

local notation "R₀" => discreteSections F C hC π hπ x
local notation "w₀" => principalWeight F (discreteCharacter π hπ) x

theorem discreteSections_sectionNorm : (R₀).SectionNorm (sectionMeasure F C hC) := by
  let φ : (R₀).sections → C((I₀).K, ℂ) := fun v =>
    (recover I₀ w₀ dk v).val.comp ⟨Subtype.val, continuous_subtype_val⟩
  exact sectionNorm_of_scalar R₀ dk (sectionPoint F C hC) (sectionPoint_embedding F C hC)
    φ (fun _ _ => rfl) (norm_recover I₀ w₀ dk)

theorem discreteSections_determined (v : (R₀).sections)
    (hv : ∀ k, (R₀).eval v (sectionPoint F C hC k) = 0) : v = 0 := by
  apply (discreteSections_sectionNorm F C hC π hπ x).determined (sectionMeasure_ae F C hC) v
  rintro _ ⟨k,rfl⟩
  exact hv k

end SplitDual.Upper
end Langlands.TraceFormula.Ordinary.OutsideRatios
