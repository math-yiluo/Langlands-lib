import Langlands.TraceFormula.CyclicScalarSphericalTraceComparisonDischarge
import Langlands.TraceFormula.CyclicStableCuspidalHeckeExpansionOnSplitCentre
import Langlands.TraceFormula.CyclicScalarUniquePlaceBridge
import Langlands.TraceFormula.CyclicShiftSplitUnramifiedAtInfinity
import Langlands.TraceFormula.CuspidalHeckeFamilyIsolation

/-!
# Hecke-weighted expansions on the split centre from a choice of auxiliary tests

`CyclicStableCuspidalHeckeExpansionOnSplitCentreOfTestChoiceStatement` asserts that
`CyclicStableCuspidalHeckeExpansionOnSplitCentreStatement` follows from four inputs:

* the global matching statement;
* the fundamental lemma;
* the recovery of cuspidal Euler constituents;
* `CyclicSplitPlaceRegularPairTestChoiceStatement`, a choice of tests at the places other than
  `v` for the regularly supported concordant pairs at `v`.

The proof applies `cyclicScalarSphericalTraceComparisonDischarge`, passes to Hecke-weighted
comparisons by `HasCuspidalSphericalTraceComparison.to_heckeComparison`, and changes coordinates
by `heckeExpansionConclusion_of_uniquePlace`. See the paired Markdown.
-/

noncomputable section

universe u uV uW

set_option autoImplicit false

open IsDedekindDomain MeasureTheory
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic Langlands.Automorphic.Unramified Langlands.BaseChange
open Langlands.HarmonicAnalysis
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension
open scoped Langlands.TraceFormula.PlaceCompletion

namespace Langlands.TraceFormula

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000

attribute [local instance] Langlands.TraceFormula.stableComparisonRationalAddCommGroup
  Langlands.TraceFormula.stableComparisonContinuousAddCommGroup
  Langlands.TraceFormula.stableComparisonSmoothAddCommGroup
  Langlands.TraceFormula.stableComparisonFormsAddCommGroup
  Langlands.TraceFormula.stableComparisonLocalSpaceAddCommGroup

private local instance splitTestChoiceMeasurable {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : MeasurableSpace (GeneralLinear n R) := borel _
private local instance splitTestChoiceBorel {R : Type*} [CommRing R]
    [TopologicalSpace R] (n : ℕ) : BorelSpace (GeneralLinear n R) := ⟨rfl⟩

private local instance splitTestChoiceAlgebra {F E : Type u} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (v : Langlands.Global.FinitePlace F) :
    Algebra (v.adicCompletion F) (LocalBaseChangeAlgebra F E (.inr v)) :=
  LocalBaseChangeAlgebra.algebra F E (.inr v)
private local instance splitTestChoiceModuleFinite {F E : Type u} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [FiniteDimensional F E]
    (v : Langlands.Global.FinitePlace F) :
    Module.Finite (v.adicCompletion F) (LocalBaseChangeAlgebra F E (.inr v)) :=
  LocalBaseChangeAlgebra.moduleFinite F E (.inr v)
private local instance splitTestChoiceModuleTopology {F E : Type u} [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] (v : Langlands.Global.FinitePlace F) :
    IsModuleTopology (v.adicCompletion F) (LocalBaseChangeAlgebra F E (.inr v)) :=
  LocalBaseChangeAlgebra.isModuleTopology F E (.inr v)
private local instance splitTestChoiceLowerT2 {F : Type u} [Field F] [NumberField F]
    (v : Langlands.Global.FinitePlace F) (n : ℕ) :
    T2Space (GeneralLinear n (v.adicCompletion F)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact LocalFieldTopology.generalLinear_t2Space (v.adicCompletion F) n
private local instance splitTestChoiceLowerLC {F : Type u} [Field F] [NumberField F]
    (v : Langlands.Global.FinitePlace F) (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n (v.adicCompletion F)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion F) n
private local instance splitTestChoiceLowerTD {F : Type u} [Field F] [NumberField F]
    (v : Langlands.Global.FinitePlace F) (n : ℕ) :
    TotallyDisconnectedSpace (GeneralLinear n (v.adicCompletion F)) := by
  let := FiniteCompletion.valuativeRel v
  let := FiniteCompletion.isNonarchimedeanLocalField v
  exact LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion F) n

/-- **A choice of auxiliary tests for the regularly supported concordant pairs.** Under the
hypotheses of `CyclicStableCuspidalHeckeExpansionOnSplitCentreStatement`, the predicate
`CyclicScalarPlaceTestChoice` holds at `v` for the family of regularly supported concordant
pairs at `v` with lower determinants in the norm group (`RegularNormConcordantPair` for
`localGalois`, `l` and the normalized finite Haar measures `finiteIntegralHaar`,
`finiteWeilProductHaar`), with lower tests the second and upper tests the first components. -/
def CyclicSplitPlaceRegularPairTestChoiceStatement : Prop :=
  ∀ (F E : Type u) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [FiniteDimensional F E] [CompactSpace (AdeleQuotient F)]
    [CompactSpace (AdeleQuotient E)]
    (σ : E ≃ₐ[F] E) (l : ℕ), IsCyclicAlgebra σ l → 2 ≤ l →
    (∀ u : NumberField.InfinitePlace F, IsCyclicShiftSplit F E u.Completion σ l) →
    ∀ (v : Langlands.Global.FinitePlace F) (w : FinitePlacesAbove E v),
      (∀ w' : FinitePlacesAbove E v, w' = w) →
    ∀ (v₁ v₂ : Langlands.Global.FinitePlace F), v₁ ≠ v₂ →
      IsCyclicShiftSplit F E (v₁.adicCompletion F) σ l →
      IsCyclicShiftSplit F E (v₂.adicCompletion F) σ l →
    ∀ (r : ℕ) (T : CuspidalOperatorRealization E r)
      (P : CuspidalSpectralPresentation.{u, uW} T),
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T →
      CuspidalPairPoles.IsTrivialOnSplitCentre T →
      T.isoClass.IsGaloisStable σ →
      (∀ w₁ : FinitePlacesAbove E v₁, (P.localComponent w₁.1).IsSupercuspidal) →
      (∀ w₂ : FinitePlacesAbove E v₂, (P.localComponent w₂.1).IsSupercuspidal) →
      CyclicScalarPlaceTestChoice F E r σ l v T
        (X := RegularNormConcordantPair (K := v.adicCompletion F)
          (L := LocalBaseChangeAlgebra F E (.inr v)) (localGalois F E σ (.inr v)) l
          (finiteIntegralHaar F (r + 1) v) (finiteWeilProductHaar F E (r + 1) v))
        (fun x => x.val.2) (fun x => x.val.1)

/-- **Hecke-weighted expansions on the split centre from a choice of auxiliary tests.** The
global matching statement, the fundamental lemma, the recovery of cuspidal Euler constituents
and `CyclicSplitPlaceRegularPairTestChoiceStatement` imply
`CyclicStableCuspidalHeckeExpansionOnSplitCentreStatement`. -/
def CyclicStableCuspidalHeckeExpansionOnSplitCentreOfTestChoiceStatement : Prop :=
  GeneralLinearBaseChangeGlobalMatchingStatement.{u} →
  FundamentalLemmaStatement.{u, u} →
  CuspidalEulerConstituentRecoveryStatement.{u, u} →
  CyclicSplitPlaceRegularPairTestChoiceStatement.{u, uW} →
  CyclicStableCuspidalHeckeExpansionOnSplitCentreStatement.{u, uV, uW}

/-- Proof of `CyclicStableCuspidalHeckeExpansionOnSplitCentreOfTestChoiceStatement`. -/
theorem cyclicStableCuspidalHeckeExpansionOnSplitCentre_of_testChoice :
    CyclicStableCuspidalHeckeExpansionOnSplitCentreOfTestChoiceStatement.{u, uV, uW} := by
  intro hGM hFL hRec hTC F E _ _ _ _ _ _ _ σ l hσ hl hinf v w hw v₁ v₂ h12 h₁ h₂
    r T P hT hsplit hstable hsc₁ hsc₂ hIrr hAdm
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  have hun : IsUnramifiedAtInfinitePlaces F E := cyclicShiftSplitUnramifiedAtInfinity F E σ l hinf
  have hrec : CuspidalEulerConstituentRecoveryAt.{u, u} E :=
    HeckeIsolation.recoveryAt_of_statement hRec
  have hChoice := hTC F E σ l hσ hl hinf v w hw v₁ v₂ h12 h₁ h₂ r T P hT hsplit hstable hsc₁ hsc₂
  have hD := cyclicScalarSphericalTraceComparisonDischarge.{u, uV, uW, u} F E r σ l v w hw T P
    _ _ hGM hFL hrec hσ hl hun hstable hsplit hIrr hAdm hChoice
  refine hD.elim fun hτ hD => hD.elim fun B hB => ?_
  exact heckeExpansionConclusion_of_uniquePlace σ l v w hw r P
    (Exists.intro hτ (Exists.intro B hB.to_heckeComparison))

end Langlands.TraceFormula
