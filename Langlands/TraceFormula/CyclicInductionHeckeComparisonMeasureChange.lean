import Langlands.BaseChange.CyclicInductionDiscreteSeriesGlobalComparisonReduction
import Langlands.TraceFormula.CyclicInductionCuspidalTraceAssembly

/-! # Changing the Haar measures in the cuspidal Hecke comparison -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis
open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.BaseChange
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.JacquetLanglands
open scoped NNReal Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

universe uF uE uV uW

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

private local instance (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
private local instance (F : Type*) [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _

section TestScaling

variable {Y : Type*} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [TotallyDisconnectedSpace Y] {D : Type*} [AddCommGroup D] [Module ℂ D]
  (μ : Measure Y) [μ.IsHaarMeasure] (π : Representation ℂ Y D) (hπ : IsAdmissible π)

private theorem ordinaryTrace_testScale (t : ℝ≥0) (f : SchwartzBruhat Y) :
    Character.distribution μ π hπ ((t : ℂ) • f) =
      Character.distribution (t • μ) π hπ f := by
  rw [map_smul, smul_eq_mul, distribution_smul_measure]

private theorem twistedTrace_testScale (t : ℝ≥0) (A : Module.End ℂ D) (f : SchwartzBruhat Y) :
    twistedDistribution μ π hπ A ((t : ℂ) • f) =
      twistedDistribution (t • μ) π hπ A f := by
  rw [map_smul, smul_eq_mul, twistedDistribution_smul_measure]

end TestScaling

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [Module.Finite F E] [IsGalois F E]
  [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
  {v : FinitePlace F} (w : FinitePlacesAbove E v) (hw : ∀ q, q = w)
  (σ : E ≃ₐ[F] E) {l m r : ℕ} (hr : r + 1 = (m + 1) * l)
  {T : CuspidalOperatorRealization E m} (P : CuspidalSpectralPresentation.{uE, uW} T)

set_option hygiene false in local notation "Fᵥ" => FiniteCompletion F v
set_option hygiene false in local notation "E𝓌" => FiniteCompletion E w.1
set_option hygiene false in local notation "G" => GeneralLinear ((m + 1) * l) Fᵥ
set_option hygiene false in local notation "H" => GeneralLinear (m + 1) E𝓌
set_option hygiene false in local notation "θ" => uniquePlaceCompletionAutEquiv w hw σ

private local instance : w.1.asIdeal.LiesOver v.asIdeal := w.2
private local instance : ValuativeRel Fᵥ := FiniteCompletion.valuativeRel v
private local instance : ValuativeRel E𝓌 := FiniteCompletion.valuativeRel w.1
private local instance : IsNonarchimedeanLocalField Fᵥ := FiniteCompletion.isNonarchimedeanLocalField v
private local instance : IsNonarchimedeanLocalField E𝓌 := FiniteCompletion.isNonarchimedeanLocalField w.1
private local instance : MeasurableSpace G := borel _
private local instance : BorelSpace G := ⟨rfl⟩
private local instance : MeasurableSpace H := borel _
private local instance : BorelSpace H := ⟨rfl⟩

variable (κ : Fᵥˣ →* Circle) (b : Module.Basis (Fin l) Fᵥ E𝓌) (e₀ : E𝓌)
  (μG : Measure G) [μG.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure]
  (νG : Measure G) [νG.IsHaarMeasure] (νH : Measure H) [νH.IsHaarMeasure]

/-- The Hecke-weighted cuspidal trace comparison at a unique place survives
independent changes of the lower and upper Haar measures. -/
def CyclicInductionHeckeComparisonMeasureChangeStatement : Prop :=
  HasCyclicInductionCuspidalHeckeComparisonAt.{uF, uE, uV, uW} w hw σ hr P κ b e₀ μG μH →
  HasCyclicInductionCuspidalHeckeComparisonAt.{uF, uE, uV, uW} w hw σ hr P κ b e₀ νG νH

omit [Module.Finite F E] in
set_option maxHeartbeats 6500000 in
theorem cyclicInductionHeckeComparisonMeasureChange :
    CyclicInductionHeckeComparisonMeasureChangeStatement.{uF, uE, uV, uW}
      w hw σ hr P κ b e₀ μG μH νG νH := by
  intro hComparison
  have hG : ∃ s : ℝ≥0, 0 < s ∧ νG = s • μG :=
    ⟨_, Measure.haarScalarFactor_pos_of_isHaarMeasure νG μG,
      Measure.isMulLeftInvariant_eq_smul νG μG⟩
  have hH : ∃ t : ℝ≥0, 0 < t ∧ νH = t • μH :=
    ⟨_, Measure.haarScalarFactor_pos_of_isHaarMeasure νH μH,
      Measure.isMulLeftInvariant_eq_smul νH μH⟩
  obtain ⟨s, hs, hG⟩ := hG
  obtain ⟨t, ht, hH⟩ := hH
  subst νG
  subst νH
  let adjust (x : CyclicInductionRegularMatchingPair (m := m) w b κ θ e₀ (s • μG) (t • μH)) :
      CyclicInductionRegularMatchingPair (m := m) w b κ θ e₀ μG μH := by
    refine ⟨⟨(s : ℂ) • x.val.1, (t : ℂ) • x.val.2⟩, ?_, ?_, ?_⟩
    · intro g hg
      apply x.property.1 g
      intro hz
      apply hg
      change (s : ℂ) * x.val.1 g = 0
      rw [hz, mul_zero]
    · intro h hh
      apply x.property.2.1 h
      intro hz
      apply hh
      change (t : ℂ) * x.val.2 h = 0
      rw [hz, mul_zero]
    · exact areKappaMatching_of_smul_measures hs.ne' ht.ne' x.property.2.2
  obtain ⟨I, J, V, X, hSemiring, hAlgebra, η, upper, lower, c, hBound, hStar, hSum, hFibre⟩ := hComparison
  refine ⟨I, J, V, X, hSemiring, hAlgebra, η,
    (fun i x => upper i (adjust x)), (fun j x => lower j (adjust x)), c,
    hBound, hStar, fun x S h => hSum (adjust x) S h, ?_⟩
  obtain ⟨i₀, U, C, Ξ, D, o, hQ, hD, A, a, d, hI, hJ, hEuler, hInd, hOrbit, ha, hUpper, hLower⟩ :=
    hFibre
  refine ⟨i₀, U, C, Ξ, D, o, hQ, hD, A, a, d, hI, hJ, hEuler, hInd, hOrbit, ha, ?_, ?_⟩
  · intro j x
    have hScale := ordinaryTrace_testScale μH _ (hQ j) t x.val.2
    exact (hUpper j (adjust x)).trans (congrArg (fun z : ℂ => a * z) hScale)
  · intro j x
    have hScale := twistedTrace_testScale μG _ (hD j) s (A j) x.val.1
    exact (hLower j (adjust x)).trans (congrArg (fun z : ℂ => d j * z) hScale)

end Langlands.TraceFormula
