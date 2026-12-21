import Langlands.TraceFormula.TwistedDiscrete.SelectionTranslateEstimateStatement
import Langlands.TraceFormula.TwistedDiscrete.CanonicalProfileBound
import Langlands.Global.InfiniteAdelicTranslateApproximation

/-! # The translate estimate on the level-selected discrete spectrum -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula.TwistedDiscrete

open SelectedTrace

/-- Smooth compactly supported infinite factors give the translate estimate on the
entire selected discrete subspace of the canonical automorphic Hilbert space. -/
theorem levelSelectedTranslateEstimate : LevelSelectedTranslateEstimateStatement := by
  intro F _ _ G _ _ hG d hsmooth ν L V c f fs hf hfc hi
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
  obtain ⟨_,⟨R⟩⟩ := MatrixRealization.infinite_realReductiveGroup F G hG
  have hp := canonical_profile_bound hG hsmooth ν (CanonicalSelectedTrace.outside (G := G) L V)
    (awayPoints F G V) c R
  exact hasTranslateEstimate_of_profiles _ (norm_canonicalL2RightAction hG) _ R.maximalCompact
    L V f fs hf.continuous hi hp (InfiniteAdelicGroupPoints.exists_translateApproximation F G hG
      hsmooth R.maximalCompact R.isCompact_maximalCompact f hf hfc)

section Application

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G) {d : ℕ}
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)

local notation "A" => AdelicGroupPoints F G
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)
local notation "ρ" => canonicalL2RightAction F G centralSplitTorusCharacter hG

/-- The selected class expansion for smooth restricted tests, with the translate
estimate supplied by `levelSelectedTranslateEstimate`. -/
theorem levelSelectedTerm_hasSum_of_smooth (U : H ≃ₗᵢ[ℂ] H) {θ : A ≃* A} {χ : A →* Circle}
    (hU : TwistCovariant ρ θ χ U) (ν : CanonicalInfinitesimalCharacter F G hsmooth)
    (L : ∀ p : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (V : Finset (Langlands.Global.FinitePlace F)) (c : A → ℂ) (f : InfiniteAdelicGroupPoints F G → ℂ)
    (fs : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
    (hf : letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
          letI := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
          ContMDiff 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) 𝓘(ℝ, ℂ) ∞ f)
    (hfc : HasCompactSupport f)
    (hi : Integrable (restrictedAdelicTest L V f fs) (Measure.haar : Measure A)) :
    let X := canonicalIntegratedAction F G hG _ hi ∘L U.toContinuousLinearEquiv.toContinuousLinearMap
    HasSum (fun E : {E : levelSelectedParts hG hsmooth ν L V c // twistImage U E.1.1 = E.1.1} =>
      fixedTrace ρ (norm_canonicalL2RightAction hG) E.val.val.val
        (CanonicalSelectedTrace.outside (G := G) L V) X)
      (operatorTrace (summandCompression (space (levelSelectedParts hG hsmooth ν L V c)) X)) :=
  levelSelectedTerm_hasSum hG hsmooth U hU ν L V c f fs hi
    (levelSelectedTranslateEstimate F G hG d hsmooth ν L V c f fs hf hfc hi)

end Application

section Ordinary

variable {G : GroupScheme (Spec (CommRingCat.of ℚ))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G) {d : ℕ}
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)

-- In particular this covers the ordinary noncompact rank-one case over the rationals.
example (ν : CanonicalInfinitesimalCharacter ℚ G hsmooth)
    (L : ∀ p : Langlands.Global.FinitePlace ℚ, OpenSubgroup (PlaceGroupPoints ℚ G (.inr p)))
    (V : Finset (Langlands.Global.FinitePlace ℚ)) (c : AdelicGroupPoints ℚ G → ℂ)
    (f : InfiniteAdelicGroupPoints ℚ G → ℂ)
    (fs : ∀ p : Langlands.Global.FinitePlace ℚ, SchwartzBruhat (PlaceGroupPoints ℚ G (.inr p)))
    (hf : letI := fun v : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ v
          letI := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ G hsmooth
          ContMDiff 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) 𝓘(ℝ, ℂ) ∞ f)
    (hfc : HasCompactSupport f)
    (hi : Integrable (restrictedAdelicTest L V f fs) (Measure.haar : Measure (AdelicGroupPoints ℚ G))) :
    let X := canonicalIntegratedAction ℚ G hG _ hi
    IsTraceClass (summandCompression (space (levelSelectedParts hG hsmooth ν L V c)) X) ∧
    HasSum (fun E : levelSelectedParts hG hsmooth ν L V c =>
      fixedTrace (canonicalL2RightAction ℚ G centralSplitTorusCharacter hG)
        (norm_canonicalL2RightAction hG) E.val.val (CanonicalSelectedTrace.outside (G := G) L V) X)
      (operatorTrace (summandCompression (space (levelSelectedParts hG hsmooth ν L V c)) X)) :=
  levelSelected_ordinary hG hsmooth ν L V c f fs hi
    (levelSelectedTranslateEstimate ℚ G hG d hsmooth ν L V c f fs hf hfc hi)

end Ordinary

end Langlands.TraceFormula.TwistedDiscrete
