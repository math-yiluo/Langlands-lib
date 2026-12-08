import Langlands.TraceFormula.CyclicInductionTensorTraceComparison
import Langlands.TraceFormula.GeneralLinearOrdinaryTensorSimpleTraceFormula
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition

/-!
# Simple trace expansions for sums of globalization tensors

For a fixed smooth archimedean kernel, a common local cusp condition and a
common local regular elliptic support condition pass to a finite sum of
globalization tensors.
-/

noncomputable section

universe u uι

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global hiding InfinitePlace FinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions
open Langlands.JacquetLanglands Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.BaseChange Langlands.Hecke Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula

open GlobalizationTensor

attribute [local instance] generalLinearSimpleTraceIsAffine generalLinearSimpleTraceSmooth

set_option hygiene false in
local notation "Gₙ" => cyclicBaseGroup F n

set_option hygiene false in
local notation "A" => AdelicGroupPoints F Gₙ

set_option hygiene false in
local notation "tensor" => pullbackCompactAdelicTensor F n
  (GeneralLinearGroupPoints.adelicHomeomorph F n).toHomeomorph

variable (F : Type u) [Field F] [NumberField F] (n : ℕ)
  (s : Finset (Langlands.Global.FinitePlace F))

/-- Regular elliptic support of the chosen local factor controls the support of
the compact finite tensor. -/
theorem compactFiniteGlobalizationTest_regularElliptic
    (f : ∀ v : s, SchwartzBruhat (FiniteLocalGL F n v)) (v : s)
    (he : ∀ g, f v g ≠ 0 → IsRegularElliptic g) :
    ∀ x ∈ tsupport (compactFiniteGlobalizationTest F n s f).val,
      IsRegularElliptic (FiniteAdelicGL.localProjection F n v.1 x) := by
  intro x hx
  change x ∈ tsupport (finiteSchwartzTest F n s f : FiniteAdelicGL F n → ℂ) at hx
  rw [SchwartzBruhat.tsupport_eq_support] at hx
  apply he
  intro hz
  apply hx
  rw [finiteTest_eq_complement_mul F n s f v x, hz, mul_zero]

variable {Idx : Type uι} [Fintype Idx] (c : Idx → ℂ)
  (f : Idx → ∀ v : s, SchwartzBruhat (FiniteLocalGL F n v))

local notation "β" => finiteTestSum F n c (fun k => compactFiniteGlobalizationTest F n s (f k))

/-- The finite sum of tensors with a common infinite factor is itself an
archimedean–finite tensor. -/
theorem pullbackCompactAdelicTensor_globalizationSum (a : ArchimedeanGL.SmoothCompactKernel F n) :
    (tensor a β : A → ℂ) = fun g =>
      ∑ k, c k * test F n s (kernelTest F n a) (f k)
        (GeneralLinearGroupPoints.adelicHomeomorph F n g) := by
  funext g
  rw [pullbackCompactAdelicTensor_apply, adelicTestTensor_finiteTestSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [adelicTestTensor_eq_globalizationTest F n s (kernelTest F n a) a (fun _ => rfl) (f k)]
  rfl

/-- The common cusp condition gives vanishing of the radical integrals of the
finite sum with every smooth archimedean kernel. -/
theorem globalizationTensorSum_radicalVanishing
    (w : s) (hw : ∀ k, HasVanishingConstantTerms (f k w : FiniteLocalGL F n w → ℂ))
    (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive Gₙ)
    (a : ArchimedeanGL.SmoothCompactKernel F n)
    (P : ProperRationalParabolic Gₙ) (x y : A) :
    ∫ z, tensor a β (x * (z : A) * y) ∂properParabolicHaarMeasure F Gₙ hPD hG P = 0 := by
  have hloc : ∀ x y : AdelicGL F n, HasVanishingConstantTerms
      (fun g : FiniteLocalGL F n w => adelicTestTensor F n a β (x * includeFinite F n w g * y)) := by
    intro x y
    have h : (fun g : FiniteLocalGL F n w =>
        adelicTestTensor F n a β (x * includeFinite F n w g * y)) =
        fun g => ∑ k, c k * test F n s (kernelTest F n a) (f k)
          (x * includeFinite F n w g * y) := by
      funext g
      rw [adelicTestTensor_finiteTestSum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [adelicTestTensor_eq_globalizationTest F n s (kernelTest F n a) a (fun _ => rfl) (f k)]
    rw [h]
    exact hasVanishingConstantTerms_sum _ _ fun k _ =>
      (hasVanishingConstantTerms_globalizationTensor F n s (kernelTest F n a) (f k) w
        (hw k) x y).const_mul (c k)
  have hv := generalLinearCuspFormLocalVanishing F n w.1 _ hloc
  exact generalLinearRadicalIntegralVanishing F n hPD hG w.1 _
    (CompactSmoothAdelicGLTest.continuous F n (.tensor F n a β))
    (CompactSmoothAdelicGLTest.hasCompactSupport F n (.tensor F n a β)) hv P x y

/-- With a common finite place of regular elliptic support, the regrouped finite
test is supported over that locus as well. -/
theorem globalizationTensorSum_regularElliptic
    (v : s) (hv : ∀ k g, f k v g ≠ 0 → IsRegularElliptic g) :
    ∀ x ∈ tsupport (β).val, IsRegularElliptic (FiniteAdelicGL.localProjection F n v.1 x) := by
  intro x hx
  have heq : ((β).val : FiniteAdelicGL F n → ℂ) =
      fun x => ∑ k, c k * (compactFiniteGlobalizationTest F n s (f k)).val x :=
    funext (finiteTestSum_apply F n c (fun k => compactFiniteGlobalizationTest F n s (f k)))
  rw [heq] at hx
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (tsupport_finsetSum_subset c _ hx)
  exact compactFiniteGlobalizationTest_regularElliptic F n s (f k) v (hv k) x hk

variable (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive Gₙ)
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ Gₙ)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
  (hc : IsCentral i) [(Measure.haar : Measure (normOneSubgroup F Gₙ)).IsMulRightInvariant]

local notation "μ" => (Measure.haar : Measure A)
local notation "S" => fullAEL2CuspidalSubmodule F Gₙ hPD hG T i hi I e hc
local notation "R" => haarQuotientL2IntegratedAction F Gₙ T i hi I e hc μ
local notation "average" => globalizationNormOneAverage F Gₙ T i hi I e hc
local notation "Γ" => rationalNormOneSubgroup F Gₙ
local notation "G₁" => normOneSubgroup F Gₙ

/-- The finite sum has an ordinary simple geometric expansion and a trace-class
integrated operator with cuspidal range. -/
def GeneralLinearGlobalizationTensorSumTraceStatement : Prop :=
  ∀ (_hn : 0 < n) (a : ArchimedeanGL.SmoothCompactKernel F n) (w v : s),
    (∀ k, HasVanishingConstantTerms (f k w : FiniteLocalGL F n w → ℂ)) →
    (∀ k g, f k v g ≠ 0 → IsRegularElliptic g) →
    let ψ := tensor a β
    ∃ hp : Integrable ψ μ,
      IsTraceClass (R ψ hp) ∧ (∀ x, R ψ hp x ∈ S) ∧
      GeneralLinearGeometricExpansionAt F n v.1 (average ψ) (fun r =>
        SimpleTraceGeometricExpansion Γ (MonoidHom.id G₁) Measure.haar (average ψ)
          (operatorTrace (R ψ hp)) r)

theorem generalLinearGlobalizationTensorSumTrace :
    GeneralLinearGlobalizationTensorSumTraceStatement F n s c f hPD hG T i hi I e hc := by
  intro hn a w v hw hv
  exact generalLinearOrdinaryTensorSimpleTraceFormula F n hPD hG T i hi I e hc hn a β
    (globalizationTensorSum_radicalVanishing F n s c f w hw hPD hG) v.1
    (globalizationTensorSum_regularElliptic F n s c f v hv)

end Langlands.TraceFormula
