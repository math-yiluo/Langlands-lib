import Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTerm

/-! # The translate estimate on the selected discrete part (statement)

The trace identities of `Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTerm` take the
translate estimate `SelectedTrace.HasTranslateEstimate` of the restricted test as a hypothesis.
This module states, without proof, that the estimate holds on the selected subspace at fixed
infinitesimal character for every smooth compactly supported archimedean factor.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.HarmonicAnalysis
open scoped Manifold ContDiff

namespace Langlands.TraceFormula.TwistedDiscrete

open SelectedTrace

/-- **Translate estimate on the selected discrete part.** Let `F` be a number field, `G` a
connected reductive group over `F`, smooth of relative dimension `d`, and `ρ` the right regular
representation on the canonical `L²`. For an infinitesimal character `ν`, open subgroups `L p`
of `G(F_p)`, a finite set `V` of finite places and `c : G(𝔸) → ℂ`, let `D` be the closed span of
the selected isotypic parts `levelSelectedParts hG hsmooth ν L V c`. If the archimedean factor
`finf` is smooth (for the Library's Lie group structure on `G(F_∞)`) with compact support, the
factors `fs p` are Schwartz–Bruhat, and the restricted test
`f = 1_{∏_{p ∉ V} L_p} · finf · ∏_{p ∈ V} fs p` is integrable for Haar measure on `G(𝔸)`, then
`f` has a translate estimate on `D`: integrable approximants `a n` whose translate spaces in `D`
have dimension at most `B (n + 1)^e`, with `‖f - a n‖₁ ≤ C / (n + 1)^(e + 2)`. -/
def LevelSelectedTranslateEstimateStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G) (d : ℕ)
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (ν : CanonicalInfinitesimalCharacter F G hsmooth)
    (L : ∀ p : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (V : Finset (Langlands.Global.FinitePlace F)) (c : AdelicGroupPoints F G → ℂ)
    (finf : InfiniteAdelicGroupPoints F G → ℂ)
    (fs : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p))),
    (letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
     letI := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
     ContMDiff 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) 𝓘(ℝ, ℂ) ∞ finf) →
    HasCompactSupport finf →
    Integrable (restrictedAdelicTest L V finf fs) (Measure.haar : Measure (AdelicGroupPoints F G)) →
    HasTranslateEstimate (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
      (Measure.haar : Measure (AdelicGroupPoints F G))
      (space (levelSelectedParts hG hsmooth ν L V c)) (restrictedAdelicTest L V finf fs)

end Langlands.TraceFormula.TwistedDiscrete
