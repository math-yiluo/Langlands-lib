import Langlands.TraceFormula.Local.ConstantTerm.IwasawaProof
import Langlands.TraceFormula.Ordinary.OutsideSplitBorelSum
import Langlands.TraceFormula.Ordinary.OutsideSplitModulus
import Langlands.Global.AdelicParabolicModulus

/-! # Normalized constant terms for the split upper Borel -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.Global Langlands.CompactIwasawa
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open Local.ConstantTerm

/-- With probability Haar on the compact group, the first marginal gives the
unique normalization of the radical measure required for Iwasawa integration. -/
theorem InducingKernel.marginal_spec
    {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [LocallyCompactSpace M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (I : IwasawaChart G M) (dg : Measure G) [dg.IsHaarMeasure] (dm : Measure M)
    [dm.IsHaarMeasure] (dk : Measure I.K) [dk.IsHaarMeasure] [IsProbabilityMeasure dk] :
    (I.radicalMeasure dg dm).fst.IsHaarMeasure ∧
      I.radicalMeasure dg dm = (I.radicalMeasure dg dm).fst.prod dk := by
  obtain ⟨du, hu, dk', hk, h⟩ := (I.radicalMeasure_spec dg dm).1
  have he : I.radicalMeasure dg dm = (haarScalarFactor dk' dk • du).prod dk := by
    rw [h, prod_smul_left]
    conv_lhs => rw [isMulLeftInvariant_eq_smul dk' dk, Measure.prod_smul_right]
  rw [he, fst_prod]
  exact ⟨IsHaarMeasure.nnreal_smul _ (haarScalarFactor_pos_of_isHaarMeasure dk' dk).ne', rfl⟩

namespace SplitDual.Upper
open InducingKernel

variable (F : Type) [Field F] [NumberField F]
  (C : TestCompacts F (ambientGroup F)) (hC : IsMaximalCompact C.K)

local notation "G₀" => AdelicGroupPoints F (ambientGroup F)
local notation "M₀" => AdelicGroupPoints F (group F)

/-- Probability Haar on the compact subgroup of the upper chart. -/
abbrev compactMeasure : Measure (testChart F C hC).K :=
  compactHaarProbability F (ambientGroup F) (testChart F C hC).K (testChart F C hC).compact

/-- Haar on the upper radical for fixed Haar on the ambient group and torus. -/
def unipotentMeasure : Measure (testChart F C hC).U :=
  ((testChart F C hC).radicalMeasure haar haar).fst

instance unipotentMeasure_haar : (unipotentMeasure F C hC).IsHaarMeasure :=
  (marginal_spec (testChart F C hC) haar haar (compactMeasure F C hC)).1

theorem measure_eq :
    (testChart F C hC).radicalMeasure haar haar =
      (unipotentMeasure F C hC).prod (compactMeasure F C hC) :=
  (marginal_spec (testChart F C hC) haar haar (compactMeasure F C hC)).2

theorem iwasawa :
    (testChart F C hC).IsIwasawaMeasure haar haar
      ((unipotentMeasure F C hC).prod (compactMeasure F C hC)) := by
  rw [← measure_eq]
  exact ((testChart F C hC).radicalMeasure_spec _ _).2

variable (f : C.ordinary.space)

/-- Compactly supported test on the torus obtained by normalized descent. -/
def torusTest : C_c(M₀, ℂ) :=
  descend (testChart F C hC) (adelicTest C f) (unipotentMeasure F C hC)
    (compactMeasure F C hC) (density F)

theorem torusTest_eq (m : M₀) :
    torusTest F C hC f m =
      (testChart F C hC).ordinaryChart.constantTerm haar haar 1 (adelicTest C f) m :=
  descend_eq_constantTerm (testChart F C hC) (adelicTest C f) haar _ _ haar
    (measure_eq F C hC) (density F)
    (density_eq_sqrt F (testChart F C hC) (testChart_embed F C hC) (testChart_radical F C hC)) m

theorem smooth_torusTest : IsAdelicSmoothFunction F (group F) (torusTest F C hC f) :=
  smooth_test F C hC f _ _

/-- Full compact picture operator for the normalized choice of measures. -/
def normalizedOp (χ : HeckeCharacter F) (x : ℝ) :
    Lp ℂ 2 (compactMeasure F C hC) →L[ℂ] Lp ℂ 2 (compactMeasure F C hC) :=
  inducedOp (testChart F C hC) C f (unipotentMeasure F C hC) (compactMeasure F C hC) (density F) χ x

theorem normalizedOp_section (χ : HeckeCharacter F) (x : ℝ) (φ : C(G₀, ℂ))
    (hφ : ∀ (m : M₀) (u : (testChart F C hC).U) (g : G₀),
      φ (embed F m * u.val * g) =
        (NNReal.sqrt ((testChart F C hC).ordinaryChart.modulus m) : ℂ) *
          onAdeles (twist χ x) m * φ g)
    (v : Lp ℂ 2 (compactMeasure F C hC))
    (hv : (v : (testChart F C hC).K → ℂ) =ᵐ[compactMeasure F C hC] fun k => φ k.val) :
    (normalizedOp F C hC f χ x v : (testChart F C hC).K → ℂ) =ᵐ[compactMeasure F C hC]
      fun k => ∫ g, adelicTest C f g * φ (k.val * g) ∂haar := by
  apply operator_section (testChart F C hC) (adelicTest C f) haar _ _ haar
    (iwasawa F C hC) (density F * (⟨onAdeles (twist χ x), continuous_onAdeles _⟩ : C(M₀, ℂ)))
    φ _ v hv
  intro m u g
  rw [testChart_embed, hφ, ContinuousMap.mul_apply, density_eq_sqrt F _ (testChart_embed F C hC)
    (testChart_radical F C hC)]
  rfl

theorem normalizedOp_trace (χ : HeckeCharacter F) (x : ℝ) :
    IsTraceClass (normalizedOp F C hC f χ x) ∧
    operatorTrace (normalizedOp F C hC f χ x) =
      testTransform χ
        ((testChart F C hC).ordinaryChart.constantTerm haar haar 1 (adelicTest C f)) x := by
  rw [← show ⇑(torusTest F C hC f) = (testChart F C hC).ordinaryChart.constantTerm haar haar 1
    (adelicTest C f) from funext (torusTest_eq F C hC f)]
  exact inducedOp_trace (testChart F C hC) C f _ _ (density F) (testChart_infinite F C hC) χ x

end SplitDual.Upper
end Langlands.TraceFormula.Ordinary.OutsideRatios
