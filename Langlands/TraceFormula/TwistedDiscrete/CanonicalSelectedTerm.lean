import Langlands.TraceFormula.TwistedDiscrete.CanonicalSelection
import Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTrace
import Langlands.TraceFormula.TwistedDiscrete.DiscreteTwistedTraceProof

/-! # The `M = G` term of the selected discrete part on the canonical `L²`

The selection `canonicalSelectedParts` at level `K = outside L V` and with `GV` the points
outside `V`, fed into the class expansion of `CanonicalSelectedTrace`.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula.TwistedDiscrete

open SelectedTrace

section Away

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left]

/-- The points of `G(𝔸_F)` outside `V`: trivial coordinate at infinity and at every finite place
of `V`. This is the group `G(𝔸^V)` of the source, embedded in `G(𝔸_F)`. -/
def awayPoints (V : Finset (Langlands.Global.FinitePlace F)) :
    Subgroup (AdelicGroupPoints F G) where
  carrier := {x | infinite F G x = 1 ∧ ∀ p ∈ V, atPlace F G (.inr p) x = 1}
  one_mem' := ⟨map_one _, fun _ _ => map_one _⟩
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨by rw [map_mul, hx, hy, one_mul], fun p hp => by
      rw [map_mul, hx' p hp, hy' p hp, one_mul]⟩
  inv_mem' := by
    rintro x ⟨hx, hx'⟩
    exact ⟨by rw [map_inv, hx, inv_one], fun p hp => by rw [map_inv, hx' p hp, inv_one]⟩

theorem mem_awayPoints (V : Finset (Langlands.Global.FinitePlace F)) (x : AdelicGroupPoints F G) :
    x ∈ awayPoints F G V ↔ infinite F G x = 1 ∧ ∀ p ∈ V, atPlace F G (.inr p) x = 1 :=
  Iff.rfl

/-- The level subgroup `K^V = ∏_{p ∉ V} L_p` lies in `G(𝔸^V)`. -/
theorem outside_le_awayPoints
    (L : ∀ p : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (V : Finset (Langlands.Global.FinitePlace F)) :
    CanonicalSelectedTrace.outside (G := G) L V ≤ awayPoints F G V :=
  fun _ hx => ⟨hx.1, hx.2.1⟩

end Away

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G) {d : ℕ}
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)

/-- **The selection at level `L` outside `V`**: `canonicalSelectedParts` with `K = ∏_{p ∉ V} L_p`
(trivial at infinity and in `V`) and `GV = G(𝔸^V)`. -/
abbrev levelSelectedParts (ν : CanonicalInfinitesimalCharacter F G hsmooth)
    (L : ∀ p : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (V : Finset (Langlands.Global.FinitePlace F)) (c : AdelicGroupPoints F G → ℂ) :
    Set (isotypicParts (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
      (norm_canonicalL2RightAction hG)) :=
  canonicalSelectedParts F G hG hsmooth ν (CanonicalSelectedTrace.outside (G := G) L V)
    (awayPoints F G V) c

/-- The closed span used by `DiscreteTermSeparation` for the canonical selection is the selected
subspace. -/
theorem space_canonicalSelectedParts (ν : CanonicalInfinitesimalCharacter F G hsmooth)
    (K GV : Subgroup (AdelicGroupPoints F G)) (c : AdelicGroupPoints F G → ℂ) :
    space (canonicalSelectedParts F G hG hsmooth ν K GV c) =
      canonicalSelectedSubspace F G hG hsmooth ν K GV c :=
  rfl

variable (U : Lp ℂ 2 (canonicalMeasure F G) ≃ₗᵢ[ℂ] Lp ℂ 2 (canonicalMeasure F G))
  {θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G} {ω : AdelicGroupPoints F G →* Circle}
  (hU : TwistCovariant (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG) θ ω U)

local notation "U'" => U.toContinuousLinearEquiv.toContinuousLinearMap

include hU in
/-- **The `M = G` term on the prescribed tests.** For a twist `U` and the restricted test
`f = 1_{K^V} ⊗ f_∞ ⊗ ⨂_{p ∈ V} f_p`, the compression of `R(f) ∘ U` to the selected subspace is
trace class and its trace is the sum, over the selected isotypic parts fixed by `U`, of the traces
on their `K^V`-fixed vectors. The analytic input is the translate estimate `he`. -/
theorem levelSelectedTerm_eq (ν : CanonicalInfinitesimalCharacter F G hsmooth)
    (L : ∀ p : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (V : Finset (Langlands.Global.FinitePlace F)) (c : AdelicGroupPoints F G → ℂ)
    (finf : InfiniteAdelicGroupPoints F G → ℂ)
    (fs : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
    (hf : Integrable (restrictedAdelicTest L V finf fs)
      (Measure.haar : Measure (AdelicGroupPoints F G)))
    (he : HasTranslateEstimate (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
      (Measure.haar : Measure (AdelicGroupPoints F G))
      (space (levelSelectedParts hG hsmooth ν L V c)) (restrictedAdelicTest L V finf fs)) :
    IsTraceClass (summandCompression (space (levelSelectedParts hG hsmooth ν L V c))
      (canonicalIntegratedAction F G hG _ hf ∘L U')) ∧
    CanonicalSelectedTrace.term hG U (levelSelectedParts hG hsmooth ν L V c)
        (CanonicalSelectedTrace.outside (G := G) L V) _ hf =
      operatorTrace (summandCompression (space (levelSelectedParts hG hsmooth ν L V c))
        (canonicalIntegratedAction F G hG _ hf ∘L U')) :=
  CanonicalSelectedTrace.term_eq_restricted hG U _ discreteTwistedTrace hU L V finf fs hf he

include hU in
/-- The class expansion of the `M = G` term as a sum: the traces on the `K^V`-fixed vectors of
the selected isotypic parts fixed by `U` sum to the compression trace. -/
theorem levelSelectedTerm_hasSum (ν : CanonicalInfinitesimalCharacter F G hsmooth)
    (L : ∀ p : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (V : Finset (Langlands.Global.FinitePlace F)) (c : AdelicGroupPoints F G → ℂ)
    (finf : InfiniteAdelicGroupPoints F G → ℂ)
    (fs : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
    (hf : Integrable (restrictedAdelicTest L V finf fs)
      (Measure.haar : Measure (AdelicGroupPoints F G)))
    (he : HasTranslateEstimate (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
      (Measure.haar : Measure (AdelicGroupPoints F G))
      (space (levelSelectedParts hG hsmooth ν L V c)) (restrictedAdelicTest L V finf fs)) :
    HasSum (fun E : {E : levelSelectedParts hG hsmooth ν L V c // twistImage U E.1.1 = E.1.1} =>
      fixedTrace (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
        (norm_canonicalL2RightAction hG) E.val.val.val
        (CanonicalSelectedTrace.outside (G := G) L V)
        (canonicalIntegratedAction F G hG _ hf ∘L U'))
      (operatorTrace (summandCompression (space (levelSelectedParts hG hsmooth ν L V c))
        (canonicalIntegratedAction F G hG _ hf ∘L U'))) :=
  CanonicalSelectedTrace.hasSum_fixed hG U _ _ discreteTwistedTrace hU _ hf
    (CanonicalSelectedTrace.leftInvariant L V finf fs) he

include hU in
/-- **Separation of the `M = G` term.** If each value `I i` is the selected `M = G` term of the
restricted test `f_i` plus a remainder `R i`, then `DiscreteTermSeparation` holds for the selection
`levelSelectedParts`. -/
theorem levelSelected_separation {J : Type*} (ν : CanonicalInfinitesimalCharacter F G hsmooth)
    (L : ∀ p : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (V : Finset (Langlands.Global.FinitePlace F)) (c : AdelicGroupPoints F G → ℂ)
    (I R : J → ℂ) (finf : J → InfiniteAdelicGroupPoints F G → ℂ)
    (fs : J → ∀ p : Langlands.Global.FinitePlace F,
      SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
    (hf : ∀ i, Integrable (restrictedAdelicTest L V (finf i) (fs i))
      (Measure.haar : Measure (AdelicGroupPoints F G)))
    (he : ∀ i, HasTranslateEstimate (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
      (Measure.haar : Measure (AdelicGroupPoints F G))
      (space (levelSelectedParts hG hsmooth ν L V c)) (restrictedAdelicTest L V (finf i) (fs i)))
    (hI : ∀ i, I i = CanonicalSelectedTrace.term hG U (levelSelectedParts hG hsmooth ν L V c)
      (CanonicalSelectedTrace.outside (G := G) L V) _ (hf i) + R i) :
    DiscreteTermSeparation I R (fun i => canonicalIntegratedAction F G hG _ (hf i)) U
      (levelSelectedParts hG hsmooth ν L V c) :=
  CanonicalSelectedTrace.separation hG U _ _ discreteTwistedTrace hU I R
    (fun i => restrictedAdelicTest L V (finf i) (fs i)) hf
    (fun i => CanonicalSelectedTrace.leftInvariant L V (finf i) (fs i)) he hI

/-- **The ordinary `M = G` term.** For `θ = id` every selected isotypic part contributes the trace
of `R(f)` on its `K^V`-fixed vectors, and these sum to the trace of the compression. -/
theorem levelSelected_ordinary (ν : CanonicalInfinitesimalCharacter F G hsmooth)
    (L : ∀ p : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (V : Finset (Langlands.Global.FinitePlace F)) (c : AdelicGroupPoints F G → ℂ)
    (finf : InfiniteAdelicGroupPoints F G → ℂ)
    (fs : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
    (hf : Integrable (restrictedAdelicTest L V finf fs)
      (Measure.haar : Measure (AdelicGroupPoints F G)))
    (he : HasTranslateEstimate (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
      (Measure.haar : Measure (AdelicGroupPoints F G))
      (space (levelSelectedParts hG hsmooth ν L V c)) (restrictedAdelicTest L V finf fs)) :
    IsTraceClass (summandCompression (space (levelSelectedParts hG hsmooth ν L V c))
      (canonicalIntegratedAction F G hG _ hf)) ∧
    HasSum (fun E : levelSelectedParts hG hsmooth ν L V c =>
      fixedTrace (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
        (norm_canonicalL2RightAction hG) E.val.val
        (CanonicalSelectedTrace.outside (G := G) L V) (canonicalIntegratedAction F G hG _ hf))
      (operatorTrace (summandCompression (space (levelSelectedParts hG hsmooth ν L V c))
        (canonicalIntegratedAction F G hG _ hf))) :=
  CanonicalSelectedTrace.ordinary hG _ _ discreteTwistedTrace _ hf
    (CanonicalSelectedTrace.leftInvariant L V finf fs) he

/-- **The twisted `M = G` term for an automorphism of `G(𝔸_F)`.** For `θ` with the hypotheses of
`canonicalTwistIsometry` and `I_θ φ = φ ∘ θ⁻¹`, the compression of the twisted integrated
operator `R(f) ∘ I_θ` to the selected subspace is trace class, with trace the sum over the selected
isotypic parts fixed by `I_θ` of the traces on their `K^V`-fixed vectors. -/
theorem levelSelected_pullback (θ : AdelicGroupPoints F G ≃ₜ* AdelicGroupPoints F G)
    (hN : ∀ x : AdelicGroupPoints F G, θ x ∈ normOneSubgroup F G ↔ x ∈ normOneSubgroup F G)
    (hC : ∀ x : AdelicGroupPoints F G,
      θ x ∈ canonicalRationalSubgroup F G ↔ x ∈ canonicalRationalSubgroup F G)
    (hR : ∀ x : normOneSubgroup F G,
      subgroupAutomorphism (normOneSubgroup F G) θ hN x ∈ rationalNormOneSubgroup F G ↔
        x ∈ rationalNormOneSubgroup F G)
    (hθν : MeasurePreserving
      (quotientAutomorphism (rationalNormOneSubgroup F G)
        (subgroupAutomorphism (normOneSubgroup F G) θ hN) hR).symm
      (normOneRationalQuotientHaarMeasure F G) (normOneRationalQuotientHaarMeasure F G))
    (ν : CanonicalInfinitesimalCharacter F G hsmooth)
    (L : ∀ p : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (V : Finset (Langlands.Global.FinitePlace F)) (c : AdelicGroupPoints F G → ℂ)
    (finf : InfiniteAdelicGroupPoints F G → ℂ)
    (fs : ∀ p : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p)))
    (hf : Integrable (restrictedAdelicTest L V finf fs)
      (Measure.haar : Measure (AdelicGroupPoints F G)))
    (he : HasTranslateEstimate (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
      (Measure.haar : Measure (AdelicGroupPoints F G))
      (space (levelSelectedParts hG hsmooth ν L V c)) (restrictedAdelicTest L V finf fs)) :
    IsTraceClass (summandCompression (space (levelSelectedParts hG hsmooth ν L V c))
      (canonicalTwistedIntegratedAction F G hG θ hN hC hR hθν _ hf)) ∧
    CanonicalSelectedTrace.term hG (canonicalTwistIsometry F G hG θ hN hC hR hθν)
        (levelSelectedParts hG hsmooth ν L V c) (CanonicalSelectedTrace.outside (G := G) L V) _
        hf =
      operatorTrace (summandCompression (space (levelSelectedParts hG hsmooth ν L V c))
        (canonicalTwistedIntegratedAction F G hG θ hN hC hR hθν _ hf)) :=
  CanonicalSelectedTrace.pullback hG _ _ discreteTwistedTrace θ hN hC hR hθν _ hf
    (CanonicalSelectedTrace.leftInvariant L V finf fs) he

end Langlands.TraceFormula.TwistedDiscrete
