import Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonStatement
import Langlands.TraceFormula.CuspidalHeckeTraceAssembly

/-! # Hecke-weighted expansions for the stable cuspidal comparison -/

noncomputable section

universe uF uE uV uW

open IsDedekindDomain MeasureTheory
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic Langlands.BaseChange Langlands.HarmonicAnalysis
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

local instance heckeExpansionRationalAddCommGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (Langlands.Automorphic.RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
local instance heckeExpansionContinuousAddCommGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (Langlands.Automorphic.ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance heckeExpansionSmoothAddCommGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (Langlands.Automorphic.FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
local instance heckeExpansionFormsAddCommGroup (F : Type*) [Field F] [NumberField F]
    (n : ℕ) : AddCommGroup (Langlands.Automorphic.AutomorphicForms F n) :=
  Submodule.addCommGroup _
local instance heckeExpansionLocalSpaceAddCommGroup {F : Type*} [Field F] [NumberField F]
    {n : ℕ} {v : Langlands.Global.FinitePlace F} (A : LocalRealization F n v) :
    AddCommGroup A.Space :=
  Submodule.addCommGroup _

/-- A regularly supported concordant pair with lower determinants in the norm group. -/
abbrev RegularNormConcordantPair
    {K : Type uF} {L : Type uE} [Field K] [CommRing L] [Algebra K L] [Module.Finite K L]
    [TopologicalSpace K] [IsTopologicalRing K] [TopologicalSpace L] [IsTopologicalRing L]
    {n : ℕ} [MeasurableSpace (GeneralLinear n K)] [BorelSpace (GeneralLinear n K)]
    [MeasurableSpace (GeneralLinear n L)] [BorelSpace (GeneralLinear n L)]
    (σ : L ≃ₐ[K] L) (l : ℕ) (μF : Measure (GeneralLinear n K))
    (μE : Measure (GeneralLinear n L)) :=
  {x : SchwartzBruhat (GeneralLinear n L) × SchwartzBruhat (GeneralLinear n K) //
    AreConcordant σ l μF μE x.1 x.2 ∧
    IsSigmaRegularSupported σ l (x.1 : GeneralLinear n L → ℂ) ∧
    IsRegularSupported (x.2 : GeneralLinear n K → ℂ) ∧
    ∀ g : GeneralLinear n K, x.2 g ≠ 0 →
      GeneralLinear.determinant g ∈ (Units.map (Algebra.norm K : L →* K)).range}

/-- Uniform Hecke-weighted spectral expansions for the stable cuspidal comparison
in extension degree at least two. The distinguished twisted factor is the given
component at the place with one place above. -/
def CyclicStableCuspidalHeckeExpansionStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (σ : E ≃ₐ[F] E) (l : ℕ), IsCyclicAlgebra σ l → 2 ≤ l →
    (∀ u : NumberField.InfinitePlace F, IsCyclicShiftSplit F E u.Completion σ l) →
    ∀ (v : Langlands.Global.FinitePlace F) (w : FinitePlacesAbove E v),
      (∀ w' : FinitePlacesAbove E v, w' = w) →
    ∀ (v₁ v₂ : Langlands.Global.FinitePlace F), v₁ ≠ v₂ →
      IsCyclicShiftSplit F E (v₁.adicCompletion F) σ l →
      IsCyclicShiftSplit F E (v₂.adicCompletion F) σ l →
    ∀ (r : ℕ) (T : CuspidalOperatorRealization E r)
      (P : CuspidalSpectralPresentation.{uE, uW} T),
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T →
      T.isoClass.IsGaloisStable σ →
      (∀ w₁ : FinitePlacesAbove E v₁, (P.localComponent w₁.1).IsSupercuspidal) →
      (∀ w₂ : FinitePlacesAbove E v₂, (P.localComponent w₂.1).IsSupercuspidal) →
      (P.localComponent w.1).IsIrreducible → (P.localComponent w.1).IsAdmissible →
      letI : ValuativeRel (v.adicCompletion F) :=
        (CompletionPadic.topologicalData v).valuativeRel
      haveI : IsNonarchimedeanLocalField (v.adicCompletion F) :=
        (CompletionPadic.topologicalData v).localField
      letI : TopologicalSpace (v.adicCompletion F ⊗[F] E) :=
        moduleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E)
      haveI : IsModuleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E) := ⟨rfl⟩
      haveI : IsTopologicalRing (v.adicCompletion F ⊗[F] E) :=
        IsModuleTopology.isTopologicalRing (v.adicCompletion F) _
      haveI := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion F) (r + 1)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion F) (r + 1)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
        (v.adicCompletion F) (r + 1)
      haveI := generalLinear_t2Space_of_finite (v.adicCompletion F)
        (v.adicCompletion F ⊗[F] E) (r + 1)
      haveI := generalLinear_locallyCompactSpace_of_finite (v.adicCompletion F)
        (v.adicCompletion F ⊗[F] E) (r + 1)
      haveI := generalLinear_totallyDisconnectedSpace_of_finite (v.adicCompletion F)
        (v.adicCompletion F ⊗[F] E) (r + 1)
      let σv : (v.adicCompletion F ⊗[F] E) ≃ₐ[v.adicCompletion F]
          (v.adicCompletion F ⊗[F] E) :=
        Algebra.TensorProduct.congr AlgEquiv.refl σ
      let PiV : Representation ℂ (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E))
          (P.localComponent w.1).Space :=
        (P.localComponent w.1).representation.comp
          (Matrix.GeneralLinearGroup.map
            ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp
              (finiteTensorMap v).toRingHom))
      letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion F)) := borel _
      haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion F)) := ⟨rfl⟩
      letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) := borel _
      haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E)) := ⟨rfl⟩
      ∃ (hP : Langlands.IsAdmissible PiV) (A : SigmaIntertwiner σv (r + 1) PiV)
        (μF : Measure (GeneralLinear (r + 1) (v.adicCompletion F))) (_ : μF.IsHaarMeasure)
        (μE : Measure (GeneralLinear (r + 1) (v.adicCompletion F ⊗[F] E))) (_ : μE.IsHaarMeasure),
        HasCuspidalHeckeTraceComparison.{uF, uE, uV, uW, max uF uE,
          max uF uE, max uF uE, max uF uE} v T P μF
          (fun x : RegularNormConcordantPair σv l μF μE => x.val.2)
          (fun x => twistedDistribution μE PiV hP A.toLinearMap x.val.1)

end Langlands.TraceFormula
