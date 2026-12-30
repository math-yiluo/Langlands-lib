import Langlands.TraceFormula.Ordinary.OutsideKernelIntegrated
import Langlands.TraceFormula.Ordinary.OutsideSplitConstantTerm
import Langlands.Global.AdelicHaarUnimodularityProof

/-! # The normalized scalar principal series of adelic `SL₂` -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.Global Langlands.CompactIwasawa
open scoped CategoryTheory.MonObj CompactlySupported NNReal
open Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual.Upper
open InducingKernel

variable (F : Type) [Field F] [NumberField F]
  (C : TestCompacts F (ambientGroup F)) (hC : IsMaximalCompact C.K)

local notation "G₀" => AdelicGroupPoints F (ambientGroup F)
local notation "M₀" => AdelicGroupPoints F (group F)

theorem unipotentMeasure_right : (unipotentMeasure F C hC).IsMulRightInvariant where
  map_mul_right_eq_self u := by
    have he : (· * u) = (u * ·) := by
      funext v
      apply (radicalCoordinate F _ (testChart_radical F C hC)).injective
      rw [radicalCoordinate_mul, radicalCoordinate_mul, add_comm]
    rw [he, map_mul_left_eq_self]

variable (χ : HeckeCharacter F) (x : ℝ)

/-- The upper half modulus times the twisted Hecke character of the diagonal. -/
def principalWeight : C(M₀, ℂ) :=
  density F * ⟨onAdeles (twist χ x), continuous_onAdeles _⟩

theorem principalWeight_mul (m n : M₀) :
    principalWeight F χ x (m * n) = principalWeight F χ x m * principalWeight F χ x n := by
  have hd : density F (m * n) = density F m * density F n := by
    rw [density_eq, density_eq, density_eq, map_mul, map_mul, Units.val_mul,
      NNReal.coe_mul, Complex.ofReal_mul]
  change density F (m * n) * onAdeles (twist χ x) (m * n) =
    density F m * onAdeles (twist χ x) m * (density F n * onAdeles (twist χ x) n)
  rw [hd, map_mul, mul_mul_mul_comm]

variable (hu : χ.IsUnitary)

include hu in
theorem principalWeight_norm (m : M₀) :
    ‖principalWeight F χ x m‖₊ ^ 2 = (testChart F C hC).ordinaryChart.modulus m := by
  change ‖density F m * onAdeles (twist χ x) m‖₊ ^ 2 = _
  rw [density_eq_sqrt F _ (testChart_embed F C hC) (testChart_radical F C hC)]
  apply NNReal.eq
  rw [NNReal.coe_pow, coe_nnnorm, norm_mul, norm_onAdeles _ (twist_unitary χ hu x), mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _),
    ← NNReal.coe_pow, NNReal.sq_sqrt]

include hu in
theorem principal_shift (g : G₀) (φ : C(G₀, ℂ))
    (hφ : Covariant (testChart F C hC) (principalWeight F χ x) φ) :
    ‖restrictSection (testChart F C hC) (compactMeasure F C hC) (rightShift g φ)‖ =
      ‖restrictSection (testChart F C hC) (compactMeasure F C hC) φ‖ := by
  let : (haar : Measure G₀).IsMulRightInvariant :=
    adelicHaarUnimodularity.2 F _ (reductive_ambient F)
  let : (haar : Measure M₀).IsMulRightInvariant :=
    adelicHaarUnimodularity.2 F _ (reductive F)
  let := unipotentMeasure_right F C hC
  exact norm_rightShift _ _ haar (unipotentMeasure F C hC) haar (compactMeasure F C hC)
    (principalWeight_norm F C hC χ x hu) g φ hφ

/-- Compact picture of the normalized principal series. -/
abbrev principalSpace :=
  picture (testChart F C hC) (principalWeight F χ x) (compactMeasure F C hC)

/-- Right translation in the upper normalized principal series. -/
def principal : Representation ℂ G₀ (principalSpace F C hC χ x) :=
  induced _ _ _ (principal_shift F C hC χ x hu)

theorem norm_principal (g : G₀) (v : principalSpace F C hC χ x) :
    ‖principal F C hC χ x hu g v‖ = ‖v‖ :=
  norm_induced _ _ _ (principal_shift F C hC χ x hu) g v

theorem continuous_principal (v : principalSpace F C hC χ x) :
    Continuous fun g => principal F C hC χ x hu g v :=
  continuous_induced _ _ _ (principal_shift F C hC χ x hu) v

variable (f : C.ordinary.space)

/-- The integrated principal series on an ordinary adelic test. -/
def principalOp : principalSpace F C hC χ x →L[ℂ] principalSpace F C hC χ x :=
  integrated _ _ _ (principal_shift F C hC χ x hu) haar (adelicTest C f)

theorem principalOp_apply (v : principalSpace F C hC χ x) :
    principalOp F C hC χ x hu f v =
      ∫ g, adelicTest C f g • principal F C hC χ x hu g v ∂haar :=
  integrated_apply _ _ _ (principal_shift F C hC χ x hu) haar (adelicTest C f) v

theorem principalOp_trace :
    IsTraceClass (principalOp F C hC χ x hu f) ∧
      operatorTrace (principalOp F C hC χ x hu f) =
        operatorTrace (normalizedOp F C hC f χ x) :=
  integrated_trace _ _ _ (principal_shift F C hC χ x hu) haar (adelicTest C f) haar
    (unipotentMeasure F C hC) (iwasawa F C hC) (principalWeight_mul F χ x)
    (leftFinite_ordinary _ C f (testChart_infinite F C hC))

theorem principalOp_character :
    operatorTrace (principalOp F C hC χ x hu f) =
      testTransform χ
        ((testChart F C hC).ordinaryChart.constantTerm haar haar 1 (adelicTest C f)) x :=
  (principalOp_trace F C hC χ x hu f).2.trans (normalizedOp_trace F C hC f χ x).2

end Langlands.TraceFormula.Ordinary.OutsideRatios.SplitDual.Upper
