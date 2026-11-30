import Langlands.BaseChange.TwistedCharacterLocalIntegrabilityStatement
import Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonRankReductionStatement

/-!
# The spectral comparison for the cuspidal cyclic lift: reduction to degree at least two

Statement only (no proof). `CuspidalCyclicLiftSpectralComparisonHigherDegreeStatement` is
`CuspidalCyclicLiftSpectralComparisonPositiveRankStatement` with the additional hypothesis that
the degree `l` of the cyclic extension is not one.
`CuspidalCyclicLiftSpectralComparisonDegreeReductionStatement` is the implication from the local
integrability of twisted characters of `GL_n` over cyclic algebras over a nonarchimedean local
field of characteristic zero (`TwistedCharacterLocalIntegrabilityStatement`, Clozel) and this
restricted statement to the positive-rank statement. Assuming local integrability and the
restricted statement, the positive-rank statement follows once its case `l = 1` is established
under the original hypotheses. See the paired Markdown.

The module uses, as local instances, the five `AddCommGroup` instances declared in
`Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonStatement`, so that both
propositions are elaborated with the same instances as the full statement.
-/

noncomputable section

universe u uV uW

open NumberField IsDedekindDomain MeasureTheory
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic Langlands.BaseChange Langlands.HarmonicAnalysis
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.TraceFormula

attribute [local instance] liftComparisonRationalAddCommGroup
  liftComparisonContinuousAddCommGroup liftComparisonSmoothAddCommGroup
  liftComparisonFormsAddCommGroup liftComparisonLocalSpaceAddCommGroup

/-- **The spectral comparison for the cuspidal cyclic lift in positive rank and degree at least
two.** This is `CuspidalCyclicLiftSpectralComparisonPositiveRankStatement` with the additional
hypothesis `l ≠ 1` on the degree of the cyclic extension `L/K` (inserted after
`IsCyclicAlgebra σ l`); the other hypotheses and the conclusion are unchanged. -/
def CuspidalCyclicLiftSpectralComparisonHigherDegreeStatement : Prop :=
  ∀ (K : Type u) (L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
    (σ : L ≃ₐ[K] L) (l : ℕ), IsCyclicAlgebra σ l → l ≠ 1 →
    (∀ u : NumberField.InfinitePlace K, IsCyclicShiftSplit K L u.Completion σ l) →
    ∀ (r : ℕ), r ≠ 0 → ∀ (S : CuspidalOperatorRealization K r)
      (D : CuspidalSpectralPresentation.{u, uV} S),
      ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter S →
      (∀ v, (D.localComponent v).IsIrreducible ∧ (D.localComponent v).IsAdmissible) →
    ∀ v₁ v₂ : Langlands.Global.FinitePlace K, v₁ ≠ v₂ →
      IsCyclicShiftSplit K L (v₁.adicCompletion K) σ l →
      IsCyclicShiftSplit K L (v₂.adicCompletion K) σ l →
      (D.localComponent v₁).IsSupercuspidal → (D.localComponent v₂).IsSupercuspidal →
    ∃ (k : ℕ), k ≤ 1 ∧ ∃ (T : Fin k → CuspidalOperatorRealization L r)
      (P : ∀ j, CuspidalSpectralPresentation.{u, uW} (T j)),
      (∀ j, ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter (T j) ∧
        (P j).spectralSystem.IsArithmeticWeakBaseChangeOf D.spectralSystem ∧
        (∀ (v : Langlands.Global.FinitePlace K) (hv : v ∉ D.spectralSystem.exceptional),
          (∀ w : FinitePlacesAbove L v, w.1.asIdeal.ramificationIdx (𝓞 K) = 1) →
          ∃ hw : ∀ w : FinitePlacesAbove L v, w.1 ∉ (P j).spectralSystem.exceptional,
            ∀ w : FinitePlacesAbove L v,
              (P j).spectralSystem.eigenvalues w.1 (hw w) =
                (D.spectralSystem.eigenvalues v hv).power (w.1.asIdeal.inertiaDeg (𝓞 K))) ∧
        (∀ w : Langlands.Global.FinitePlace L,
          ((P j).localComponent w).IsIrreducible ∧ ((P j).localComponent w).IsAdmissible)) ∧
      (∀ v : Langlands.Global.FinitePlace K, IsCyclicShiftSplit K L (v.adicCompletion K) σ l →
        ∀ w : FinitePlacesAbove L v,
          letI : ValuativeRel (v.adicCompletion K) :=
            (CompletionPadic.topologicalData v).valuativeRel
          haveI : IsNonarchimedeanLocalField (v.adicCompletion K) :=
            (CompletionPadic.topologicalData v).localField
          haveI := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion K) (r + 1)
          haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) (r + 1)
          haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
            (v.adicCompletion K) (r + 1)
          letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := borel _
          haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := ⟨rfl⟩
          ∃ (hπ : Langlands.IsAdmissible (D.localComponent v).representation)
            (hT : ∀ j, Langlands.IsAdmissible (completionPlaceAboveRepresentation v w
              ((P j).localComponent w.1).representation)),
            (∀ j, (completionPlaceAboveRepresentation v w
              ((P j).localComponent w.1).representation).IsIrreducible) ∧
            ∃ (b : Fin k → ℂ) (a : ℂ), a ≠ 0 ∧
              ∀ (μ : Measure (GeneralLinear (r + 1) (v.adicCompletion K))) [μ.IsHaarMeasure]
                (f : SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion K))),
                ∑ j, b j * Character.distribution μ (completionPlaceAboveRepresentation v w
                    ((P j).localComponent w.1).representation) (hT j) f =
                  a * Character.distribution μ (D.localComponent v).representation hπ f) ∧
      (∀ (v : Langlands.Global.FinitePlace K) (w : FinitePlacesAbove L v),
        (∀ w' : FinitePlacesAbove L v, w' = w) →
        letI : ValuativeRel (v.adicCompletion K) :=
          (CompletionPadic.topologicalData v).valuativeRel
        haveI : IsNonarchimedeanLocalField (v.adicCompletion K) :=
          (CompletionPadic.topologicalData v).localField
        letI : TopologicalSpace (v.adicCompletion K ⊗[K] L) :=
          moduleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] L)
        haveI : IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] L) := ⟨rfl⟩
        haveI : IsTopologicalRing (v.adicCompletion K ⊗[K] L) :=
          IsModuleTopology.isTopologicalRing (v.adicCompletion K) _
        haveI := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion K) (r + 1)
        haveI := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) (r + 1)
        haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
          (v.adicCompletion K) (r + 1)
        haveI := generalLinear_t2Space_of_finite (v.adicCompletion K)
          (v.adicCompletion K ⊗[K] L) (r + 1)
        haveI := generalLinear_locallyCompactSpace_of_finite (v.adicCompletion K)
          (v.adicCompletion K ⊗[K] L) (r + 1)
        haveI := generalLinear_totallyDisconnectedSpace_of_finite (v.adicCompletion K)
          (v.adicCompletion K ⊗[K] L) (r + 1)
        let σv : (v.adicCompletion K ⊗[K] L) ≃ₐ[v.adicCompletion K]
            (v.adicCompletion K ⊗[K] L) :=
          Algebra.TensorProduct.congr AlgEquiv.refl σ
        ∃ (hπ : Langlands.IsAdmissible (D.localComponent v).representation)
          (hP : ∀ j, Langlands.IsAdmissible
            (tensorPlaceAboveRepresentation v w ((P j).localComponent w.1).representation))
          (A : ∀ j, SigmaIntertwiner σv (r + 1)
            (tensorPlaceAboveRepresentation v w ((P j).localComponent w.1).representation))
          (b : Fin k → ℂ) (a : ℂ), a ≠ 0 ∧
          letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := borel _
          haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := ⟨rfl⟩
          letI : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L)) :=
            borel _
          haveI : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L)) := ⟨rfl⟩
          ∀ (μF : Measure (GeneralLinear (r + 1) (v.adicCompletion K))) [μF.IsHaarMeasure]
            (μE : Measure (GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L)))
            [μE.IsHaarMeasure]
            (φ : SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L)))
            (f : SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion K))),
            AreConcordant σv l μF μE φ f →
            IsSigmaRegularSupported σv l
              (φ : GeneralLinear (r + 1) (v.adicCompletion K ⊗[K] L) → ℂ) →
            IsRegularSupported (f : GeneralLinear (r + 1) (v.adicCompletion K) → ℂ) →
            (∀ g : GeneralLinear (r + 1) (v.adicCompletion K), f g ≠ 0 →
              GeneralLinear.determinant g ∈
                (Units.map (Algebra.norm (v.adicCompletion K) :
                  (v.adicCompletion K ⊗[K] L) →* v.adicCompletion K)).range) →
              ∑ j, b j * twistedDistribution μE
                  (tensorPlaceAboveRepresentation v w ((P j).localComponent w.1).representation)
                  (hP j) (A j).toLinearMap φ =
                a * Character.distribution μF (D.localComponent v).representation hπ f)

/-- **Reduction of the positive-rank spectral comparison to degree at least two.** Given the
local integrability of twisted characters (`TwistedCharacterLocalIntegrabilityStatement` for
fields, algebras and carriers in `Type u`), the case `l ≠ 1` implies
`CuspidalCyclicLiftSpectralComparisonPositiveRankStatement`. Assuming both, the positive-rank
statement follows once its case `l = 1` is established under the original hypotheses. -/
def CuspidalCyclicLiftSpectralComparisonDegreeReductionStatement : Prop :=
  TwistedCharacterLocalIntegrabilityStatement.{u, u, u} →
    CuspidalCyclicLiftSpectralComparisonHigherDegreeStatement.{u, uV, uW} →
      CuspidalCyclicLiftSpectralComparisonPositiveRankStatement.{u, uV, uW}

end Langlands.TraceFormula
