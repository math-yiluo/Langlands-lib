import Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTerm

/-! # The contribution of one selected irreducible of multiplicity one -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Spectral

open SelectedTrace

/-- A single selected class of multiplicity one, for instance a cuspidal class.
The identity isometry gives the ordinary term. The twist may be any linear isometry
preserving the representation. The last implication compares with the trace-class
compression using the translate estimate. -/
def SingleSummandStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G) {d : ℕ}
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (ν : CanonicalInfinitesimalCharacter F G hsmooth)
    (L : ∀ p : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (V : Finset (Langlands.Global.FinitePlace F)) (c : AdelicGroupPoints F G → ℂ)
    (P : PointedIrreducible (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)),
    let ρ := canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG
    let hρ := norm_canonicalL2RightAction hG
    let S := levelSelectedParts hG hsmooth ν L V c
    let K := CanonicalSelectedTrace.outside (G := G) L V
    S = {⟨isotypicPart ρ hρ P.space, P.space, P.irreducible, rfl⟩} →
    Module.finrank ℂ (multiplicity hρ P) = 1 →
    space S = P.space ∧
    ∀ (finf : InfiniteAdelicGroupPoints F G → ℂ)
      (fs : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
      (hf : Integrable (restrictedAdelicTest L V finf fs)
        (Measure.haar : Measure (AdelicGroupPoints F G)))
      (U : Lp ℂ 2 (canonicalMeasure F G) ≃ₗᵢ[ℂ] Lp ℂ 2 (canonicalMeasure F G)),
      twistImage U P.space = P.space →
      let T := canonicalIntegratedAction F G hG _ hf ∘L U.toContinuousLinearEquiv.toContinuousLinearMap
      (∀ x ∈ P.space, T x ∈ fixedIn ρ P.space (K : Set (AdelicGroupPoints F G))) ∧
      CanonicalSelectedTrace.term hG U S K _ hf = fixedTrace ρ hρ P.space K T ∧
      (HasTranslateEstimate ρ (Measure.haar : Measure (AdelicGroupPoints F G))
        (space S) (restrictedAdelicTest L V finf fs) →
        IsTraceClass (summandCompression (space S) T) ∧
        operatorTrace (summandCompression (space S) T) = fixedTrace ρ hρ P.space K T)

end Langlands.Stabilization.Spectral
