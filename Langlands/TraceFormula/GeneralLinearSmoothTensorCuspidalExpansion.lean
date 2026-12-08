import Langlands.TraceFormula.BaseChangeTensorTraceInputs
import Langlands.TraceFormula.GeneralLinearSimpleTraceFormulaProof
import Langlands.TraceFormula.GeneralLinearTensorSimpleTraceFormulaReduction
import Langlands.TraceFormula.GeneralLinearTensorCuspidalHilbertSchmidtPositiveRank
import Langlands.TraceFormula.GlobalizationFiniteTest
import Langlands.TraceFormula.GroupSchemeCuspidalImageProof
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition

/-! # Simple trace expansions of smooth adelic tensors with cuspidal range -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global hiding FinitePlace
open Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions
open Langlands.BaseChange Langlands.GeneralLinear Langlands.HarmonicAnalysis Langlands.JacquetLanglands

namespace Langlands.TraceFormula

open GlobalizationTensor

attribute [local instance] generalLinearSimpleTraceIsAffine generalLinearSimpleTraceSmooth

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)

/-- A smooth compact archimedean kernel tensored with a finite-level test has a simple trace
expansion when a finite factor is cuspidal and another factor is supported on regular elliptic
elements. Its integrated operator has cuspidal range. -/
def GeneralLinearSmoothTensorCuspidalExpansionStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F] (n : ℕ), 0 < n →
  ∀ (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive GLₙ)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ GLₙ)
    (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I) (hc : IsCentral i)
    [(Measure.haar : Measure (normOneSubgroup F GLₙ)).IsMulRightInvariant]
    (s : Finset (Langlands.Global.FinitePlace F)) (a : ArchimedeanGL.SmoothCompactKernel F n)
    (f : ∀ v : s, SchwartzBruhat (FiniteLocalGL F n v)) (w v : s),
    HasVanishingConstantTerms (f w : FiniteLocalGL F n w → ℂ) →
    (∀ g, f v g ≠ 0 → IsRegularElliptic g) →
    let ψ := pullbackCompactAdelicTensor F n (GeneralLinearGroupPoints.adelicHomeomorph F n).toHomeomorph
      a (compactFiniteGlobalizationTest F n s f)
    ∃ hψ : Integrable ψ (Measure.haar : Measure (AdelicGroupPoints F GLₙ)),
      GeneralLinearSimpleTraceExpansion F n T i hi I e hc v.1 ψ hψ ∧
      ∀ x, haarQuotientL2IntegratedAction F GLₙ T i hi I e hc Measure.haar ψ hψ x ∈
        fullAEL2CuspidalSubmodule F GLₙ hPD hG T i hi I e hc

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4096 in
theorem generalLinearSmoothTensorCuspidalExpansion :
    GeneralLinearSmoothTensorCuspidalExpansionStatement.{u} := by
  classical
  intro F _ _ n hn hPD hG T i hi _ I _ e hc _ s a f w v hw hv ψ
  let extend (q : Langlands.Global.FinitePlace F) : SchwartzBruhat (FiniteLocalGL F n q) :=
    if hq : q ∈ s then f ⟨q, hq⟩ else 0
  let β := compactFiniteGlobalizationTest F n s f
  have hβ : β = finiteTest F n s extend := by
    apply Subtype.ext
    ext x
    change finiteSchwartzTest F n s f x = (finiteTest F n s extend).val x
    rw [finiteSchwartzTest_apply, finiteTest_apply]
    congr 1
    exact Finset.prod_congr rfl fun q _ => by simp only [extend, dite_eq_left q.2]
  have hw' : HasVanishingConstantTerms (extend w.1 : FiniteLocalGL F n w.1 → ℂ) := by
    simpa only [extend, dite_eq_left w.2] using hw
  have hloc := finiteTest_twoBlock_vanishing F n s extend w.1 w.2 hw'
  have hEll (x : AdelicGL F n) (hx : x ∈ tsupport (adelicTestTensor F n a β)) :
      IsRegularElliptic (FiniteAdelicGL.localProjection F n v.1 (AdelicGL.finite F n x)) := by
    rw [hβ] at hx
    have hs := finiteComponent_mem_tsupport F n s extend a v.1 v.2 x hx
    rw [SchwartzBruhat.tsupport_eq_support] at hs
    exact hv _ (by simpa only [extend, dite_eq_left v.2, Function.mem_support] using hs)
  have hSimple := generalLinearTensorSimpleTraceFormula_of_simpleTraceFormula
    generalLinearSimpleTraceFormula generalLinearRadicalIntegralVanishing
    F n hPD hG T i hi I e hc (generalLinearTensorCuspidalHilbertSchmidt_of_pos F n hn hPD hG
      T i hi I e hc) 1 (fun _ => a) (fun _ => β) (fun _ => w.1)
    (fun _ p q hpq hp hq ν hν x y => by
      rw [hβ]
      exact hloc p q hpq hp hq ν hν x y) v.1 (fun _ => hEll)
  have hExpansion : ∃ hψ : Integrable ψ (Measure.haar : Measure (AdelicGroupPoints F GLₙ)),
      GeneralLinearSimpleTraceExpansion F n T i hi I e hc v.1 ψ hψ := by
    have hEq : (ψ : AdelicGroupPoints F GLₙ → ℂ) = fun g =>
        adelicTestTensor F n a β (GeneralLinearGroupPoints.adelicHomeomorph F n g) := rfl
    rw [hEq]
    simpa only [Fin.sum_univ_one] using hSimple
  obtain ⟨hψ, hExp⟩ := hExpansion
  refine ⟨hψ, hExp, groupSchemeCuspidalImage F GLₙ hPD hG T i hi I e hc ψ hψ ?_⟩
  intro P x y
  let A : C_c(InfiniteAdelicGL F n, ℂ) := ⟨ArchimedeanGL.kernelToContinuousMap F n a, a.property⟩
  simp only [ψ, pullbackCompactAdelicTensor_apply,
    adelicTestTensor_eq_globalizationTest F n s A a (fun _ => rfl) f]
  exact globalizationTensorRadicalVanishing F n s A f w hw hPD hG P x y

end Langlands.TraceFormula
