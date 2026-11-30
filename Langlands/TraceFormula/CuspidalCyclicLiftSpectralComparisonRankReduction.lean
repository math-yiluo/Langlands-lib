import Langlands.Automorphic.RankOneHeckeUnramifiedPresentation
import Langlands.Representation.Character.WeightedTest
import Langlands.Representation.Clifford.Twist
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Langlands.TraceFormula.CuspidalCyclicLiftRankOne
import Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonRankReductionStatement

/-!
# Reduction of the spectral comparison for the cuspidal cyclic lift to positive rank

The theorem `cuspidalCyclicLiftSpectralComparisonRankReduction` proves
`CuspidalCyclicLiftSpectralComparisonRankReductionStatement`: the positive-rank case implies
the full spectral comparison. The case `r = 0` (`GL_1`) is proved directly: the lift of a
rank-one cuspidal realization with unitary central character `χ` is the rank-one realization of
the norm pullback `χ ∘ N_{L/K}`, with its presentation unramified exactly at the places where
`χ ∘ N_{L/K}` is unramified. See the paired Markdown.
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

/-- At a split place, an equivalence of the pulled-back upper component with the lower
component gives its admissibility, its irreducibility and the equality of characters. -/
private theorem split_of_equiv {K : Type u} {L : Type u} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] {r : ℕ} (v : Langlands.Global.FinitePlace K)
    (w : FinitePlacesAbove L v) (A : LocalRealization K (r + 1) v)
    (B : LocalRealization L (r + 1) w.1) (hA : A.IsIrreducible ∧ A.IsAdmissible)
    (e : (completionPlaceAboveRepresentation v w B.representation).Equiv A.representation) :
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
    ∃ (hπ : Langlands.IsAdmissible A.representation)
      (hT : Langlands.IsAdmissible (completionPlaceAboveRepresentation v w
        B.representation)),
      (completionPlaceAboveRepresentation v w
        B.representation).IsIrreducible ∧
        ∀ (μ : Measure (GeneralLinear (r + 1) (v.adicCompletion K))) [μ.IsHaarMeasure]
          (f : SchwartzBruhat (GeneralLinear (r + 1) (v.adicCompletion K))),
          Character.distribution μ (completionPlaceAboveRepresentation v w
              B.representation) hT f =
            Character.distribution μ A.representation hπ f := by
  let _ : ValuativeRel (v.adicCompletion K) := (CompletionPadic.topologicalData v).valuativeRel
  have _ : IsNonarchimedeanLocalField (v.adicCompletion K) :=
    (CompletionPadic.topologicalData v).localField
  have _ := LocalFieldTopology.generalLinear_t2Space (v.adicCompletion K) (r + 1)
  have _ := LocalFieldTopology.generalLinear_locallyCompactSpace (v.adicCompletion K) (r + 1)
  have _ := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (v.adicCompletion K) (r + 1)
  let _ : MeasurableSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := borel _
  have _ : BorelSpace (GeneralLinear (r + 1) (v.adicCompletion K)) := ⟨rfl⟩
  refine ⟨hA.2, isAdmissible_of_equiv e.symm hA.2, Clifford.isIrreducible_of_equiv e.symm hA.1,
    fun μ _ f => ?_⟩
  exact congrArg (fun T => T f) (Character.distribution_eq_of_equiv μ _ hA.2 e)

/-- At a place with a single place above it, a σ-lift at the distinguished tensor gives the
twisted trace identity on all concordant pairs, in particular on the regularly supported ones. -/
private theorem unique_of_isLiftAtDistinguishedTensor {K : Type u} {L : Type u} [Field K]
    [Field L] [NumberField K] [NumberField L] [Algebra K L] {r : ℕ}
    (σ : L ≃ₐ[K] L) (l : ℕ) (v : Langlands.Global.FinitePlace K) (w : FinitePlacesAbove L v)
    (hw : ∀ w' : FinitePlacesAbove L v, w' = w) (A : LocalRealization K (r + 1) v)
    (B : LocalRealization L (r + 1) w.1) (h : IsLiftAtDistinguishedTensor w hw σ l A B) :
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
    ∃ (hπ : Langlands.IsAdmissible A.representation)
      (hP : Langlands.IsAdmissible
        (tensorPlaceAboveRepresentation v w B.representation))
      (I : SigmaIntertwiner σv (r + 1)
        (tensorPlaceAboveRepresentation v w B.representation))
      (a : ℂ), a ≠ 0 ∧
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
          twistedDistribution μE
              (tensorPlaceAboveRepresentation v w B.representation)
              hP I.toLinearMap φ =
            a * Character.distribution μF A.representation hπ f := by
  obtain ⟨hA, hBt, I, c, hc, hI⟩ := h
  exact ⟨hA, hBt, I, c, hc, fun μF _ μE _ φ f hconc _ _ _ => hI μF μE φ f hconc⟩

/-- Proof of `CuspidalCyclicLiftSpectralComparisonRankReductionStatement`. -/
theorem cuspidalCyclicLiftSpectralComparisonRankReduction :
    CuspidalCyclicLiftSpectralComparisonRankReductionStatement.{u, uV, uW} := by
  intro hpos K L _ _ _ _ _ _ _ σ l hcyc hinf r S D hunit hD v₁ v₂ hne hv₁ hv₂ hsc₁ hsc₂
  by_cases hr : r = 0
  swap
  · exact hpos K L σ l hcyc hinf r hr S D hunit hD v₁ v₂ hne hv₁ hv₂ hsc₁ hsc₂
  subst hr
  obtain ⟨χ, hχu, hχ⟩ := hunit
  have hP := RankOneHecke.unramifiedPresentation_localComponent_isIrreducible_admissible.{u, uW}
    (HeckeCharacter.normComp (L := L) χ)
  have hχT := RankOneHecke.cuspidal_hasCentralCharacter (HeckeCharacter.normComp (L := L) χ)
  have hcomp := cuspidalCyclicLiftRankOneLocalComparison.{u, uV, uW} K L σ l hcyc S
    (RankOneHecke.cuspidal (HeckeCharacter.normComp (L := L) χ)) D
    (RankOneHecke.unramifiedPresentation.{u, uW} (HeckeCharacter.normComp (L := L) χ))
  have hcomp' := hcomp hD hP χ hχ hχT
  obtain ⟨hsplit, hunique⟩ := hcomp'
  refine ⟨1, le_rfl, fun _ => RankOneHecke.cuspidal (HeckeCharacter.normComp (L := L) χ),
    fun _ => RankOneHecke.unramifiedPresentation.{u, uW} (HeckeCharacter.normComp (L := L) χ),
    fun _ => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  all_goals beta_reduce
  · exact ⟨HeckeCharacter.normComp (L := L) χ,
      fun x => hχu (ideleClassNorm (K := K) (L := L) x), hχT⟩
  · exact RankOneHecke.unramifiedPresentation_normComp_isArithmeticWeakBaseChangeOf D χ hχ
  · intro v hv he
    exact RankOneHecke.unramifiedPresentation_normComp_satake D χ hχ v hv he
  · exact hP
  · intro v hv w
    obtain ⟨e⟩ := hsplit v hv w
    have hx := split_of_equiv v w (D.localComponent v)
      ((RankOneHecke.unramifiedPresentation.{u, uW} (HeckeCharacter.normComp (L := L) χ)).localComponent w.1) (hD v) e
    obtain ⟨hπ, hT, hirr, heq⟩ := hx
    refine ⟨hπ, fun _ => hT, fun _ => hirr, fun _ => 1, 1, one_ne_zero, fun μ _ f => ?_⟩
    simpa only [Fin.sum_univ_one, one_mul] using heq μ f
  · intro v w hw
    have hx := unique_of_isLiftAtDistinguishedTensor σ l v w hw (D.localComponent v)
      ((RankOneHecke.unramifiedPresentation.{u, uW} (HeckeCharacter.normComp (L := L) χ)).localComponent w.1) (hunique v w hw)
    obtain ⟨hπ, hB, I, c, hc, hI⟩ := hx
    refine ⟨hπ, fun _ => hB, fun _ => I, fun _ => 1, c, hc, ?_⟩
    intro μF _ μE _ φ f hconc hφ hf hdet
    simpa only [Fin.sum_univ_one, one_mul] using hI μF μE φ f hconc hφ hf hdet

end Langlands.TraceFormula
