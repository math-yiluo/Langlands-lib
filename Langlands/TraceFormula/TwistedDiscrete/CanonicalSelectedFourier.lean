import Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTerm
import Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectionShift
import Langlands.TraceFormula.TwistedDiscrete.SelectedFourier
import Langlands.Global.AdelicRestrictionSplitCentreFiniteVolumeProof
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Height shifts of the level-selected term on canonical automorphic L² -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis

namespace Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedFourier

open SelectedTrace SelectedFourier

/-- Distinct isotypic parts contain orthogonal unit vectors. -/
theorem countable_isotypicParts {G H : Type*} [Group G] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {ρ : Representation ℂ G H} (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) :
    Countable (isotypicParts ρ hρ) := by
  have hu (E : isotypicParts ρ hρ) : ∃ x ∈ E.1, ‖x‖ = 1 := by
    obtain ⟨V, hV, hE⟩ := E.2
    obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV.2.1
    rw [← hE]
    exact ⟨(‖v‖ : ℂ)⁻¹ • v, Submodule.smul_mem _ _ (le_isotypicPart hρ hV hv),
      by simp [norm_smul, hn]⟩
  choose u hm hn using hu
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (u i) (1 / 2))
    (fun i j hij => ?_) (fun _ => Metric.isOpen_ball)
    (fun i => ⟨u i, Metric.mem_ball_self (by norm_num)⟩)
  have ho : i.1.IsOrtho j.1 := by
    obtain ⟨V, hV, hi⟩ := i.2
    obtain ⟨W, hW, hj⟩ := j.2
    rw [← hi, ← hj]
    exact isotypicPart_isOrtho_of_ne hρ hV hW fun he =>
      hij (Subtype.ext (hi.symm.trans (he.trans hj)))
  have he := Submodule.isOrtho_iff_inner_eq.mp ho _ (hm i) _ (hm j)
  have hsq : ‖u i - u j‖ ^ 2 = 2 := by
    rw [@norm_sub_sq ℂ, hn, hn, he]
    norm_num
  rw [Function.onFun, Set.disjoint_left]
  intro z hzi hzj
  have hd := (dist_triangle (u i) z (u j)).trans_lt
    (add_lt_add (show dist (u i) z < 1 / 2 by rw [dist_comm]; exact hzi)
      (show dist z (u j) < 1 / 2 from hzj))
  rw [dist_eq_norm] at hd
  nlinarith [norm_nonneg (u i - u j)]

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)

local notation "H" => AdelicGroupPoints F G
local notation "μ" => (Measure.haar : Measure H)
local notation "ρ" => canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG
local notation "hρ" => norm_canonicalL2RightAction hG

/-- Countability on canonical L² follows from second countability and finite volume. -/
theorem countable_canonical : Countable (isotypicParts ρ hρ) := by
  let := canonicalQuotient_borelSpace F G centralSplitTorusCharacter hG
  let : IsFiniteMeasure (canonicalMeasure F G) := connectedReductiveQuotientFiniteVolume F G hG _ _
    (isSplitComponent_canonicalRestrictionComponent F G)
  let : SecondCountableTopology (CanonicalQuotient F G) :=
    TopologicalSpace.Quotient.secondCountableTopology
      (LeftCosetSpace.isOpenQuotientMap_mk (canonicalRationalSubgroup F G)).isOpenMap
  let : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  exact countable_isotypicParts hρ

variable {Λ : Type*} (p : Λ → RealCharacterDual F G →L[ℝ] ℝ)

/-- Height characters are measurable for each individual parameter. -/
theorem measurable_height (l : Λ) :
    AEStronglyMeasurable (fun g => (heightTwist F G (p l).toLinearMap g : ℂ)) μ :=
  (continuous_subtype_val.comp (Circle.exp.continuous.comp
    ((p l).continuous.comp (continuous_characterLog F G)))).aestronglyMeasurable

variable (x₀ : RealCharacterDual F G) (θa : RealCharacterDual F G →ₗ[ℝ] RealCharacterDual F G)

local notation "χ" => fun l => heightTwist F G (p l).toLinearMap
local notation "z" => fun l => (Circle.exp (p l x₀) : ℂ)
local notation "δ" => (centralDeterminant θa : ℂ)⁻¹

/-- The adelic test with both the phase at the chosen point and the central factor. -/
def normalizedTest (f : H → ℂ) (l : Λ) : H → ℂ :=
  shift (χ l) (δ * z l) f

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem normalizedTest_apply (f : H → ℂ) (l : Λ) (g : H) :
    normalizedTest p x₀ θa f l g =
      δ * (Circle.exp (p l (x₀ + characterLog F G g)) : ℂ) * f g := by
  simp only [normalizedTest, shift, heightTwist_apply, ContinuousLinearMap.coe_coe, map_add,
    Circle.exp_add, Circle.coe_mul, mul_assoc]

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
/-- The ordinary normalization at the zero functional preserves the test. -/
theorem normalizedTest_ordinary (f : H → ℂ) {l : Λ} (hl : p l = 0) :
    normalizedTest p x₀ 1 f l = f := by
  ext g
  simp [normalizedTest_apply, hl, centralDeterminant_one]

theorem integrable_normalizedTest {f : H → ℂ} (hf : Integrable f μ) (l : Λ) :
    Integrable (normalizedTest p x₀ θa f l) μ :=
  integrable_shift (δ * z l) (measurable_height p l) hf

variable {n : ℕ} (hsmooth : SmoothOfRelativeDimension n G.X.hom)
  (ν : CanonicalInfinitesimalCharacter F G hsmooth)
  (L : ∀ v : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (V : Finset (Langlands.Global.FinitePlace F)) (c : AdelicGroupPoints F G → ℂ)
  (U : Lp ℂ 2 (canonicalMeasure F G) ≃ₗᵢ[ℂ] Lp ℂ 2 (canonicalMeasure F G))
  (finf : InfiniteAdelicGroupPoints F G → ℂ)
  (fs : ∀ v : Langlands.Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr v)))
  (hf : Integrable (restrictedAdelicTest L V finf fs) (Measure.haar : Measure (AdelicGroupPoints F G)))

local notation "K" => CanonicalSelectedTrace.outside (G := G) L V
local notation "S" => levelSelectedParts hG hsmooth ν L V c
local notation "f" => restrictedAdelicTest L V finf fs
local notation "hm" => CanonicalSelectedTrace.orbit hG
local notation "Fₑ" => seriesTerm μ hm U S K χ z f hf (measurable_height p)
local notation "T" => traceAt μ hm U S χ z f hf (measurable_height p)
local notation "X" => fun l => canonicalIntegratedAction F G hG _
    (integrable_normalizedTest p x₀ θa hf l)
local notation "N" => fun l => operatorTrace (summandCompression (space S)
    (X l ∘L U.toContinuousLinearEquiv.toContinuousLinearMap))

variable {θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G} {ω : AdelicGroupPoints F G →* Circle}
  (hU : TwistCovariant (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG) θ ω U)
  (hK : IsCompact ((CanonicalSelectedTrace.outside (G := G) L V) : Set (AdelicGroupPoints F G)))
  (he : ∀ l, HasTranslateEstimate (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
    (Measure.haar : Measure (AdelicGroupPoints F G)) (space (levelSelectedParts hG hsmooth ν L V c))
    (shift (heightTwist F G (p l).toLinearMap) (Circle.exp (p l x₀) : ℂ)
      (restrictedAdelicTest L V finf fs)))

include hU hK he in
/-- The expansion on fixed vectors yields separation for the normalized integrated action. -/
theorem separation (I R : Λ → ℂ)
    (hI : ∀ l, I l = δ * (∑' E, Fₑ E l) + R l) :
    DiscreteTermSeparation I R X U S := by
  simp_rw [← CanonicalSelectedTrace.action_eq hG]
  exact SelectedFourier.separation μ hm U S K χ z f hf (measurable_height p) hU
    (CanonicalSelectedTrace.leftInvariant L V finf fs)
    (fun l _ hk => heightTwist_eq_one_of_isCompact F G _ K hK hk) he δ I R hI

include hU hK he in
/-- The normalized compression trace is integrable and its coefficient at zero
is the sum of integrals over the twist-fixed selected classes. -/
theorem coefficient_zero [MeasurableSpace Λ] (m : Measure Λ)
    (ha : AbsoluteConvergence μ hm U S K χ z f hf (measurable_height p) m) :
    Integrable N m ∧
      HasSum (fun E => δ * ∫ l, Fₑ E l ∂m)
        (coefficient m (fun l => (p l).toLinearMap.toAddMonoidHom) N 0) := by
  let := countable_canonical hG
  have hc : ∀ l, ∀ k ∈ K, χ l k = 1 :=
    fun l _ hk => heightTwist_eq_one_of_isCompact F G _ K hK hk
  have hk := CanonicalSelectedTrace.leftInvariant L V finf fs
  have h : N = fun l => δ * T l := by
    funext l
    have ht := traceClass ρ hρ μ hm (space S) (invariant S) U _
      (integrable_shift (z l) (measurable_height p l) hf) (he l)
    simp only [← CanonicalSelectedTrace.action_eq hG]
    exact (normalize ρ hρ μ hm (space S) U (χ l) (z l) δ f _
      (integrable_normalizedTest p x₀ θa hf l) ht).2
  rw [h]
  exact fourier_zero μ hm U S K χ z f hf (measurable_height p) hU hk hc he m
    (fun l => (p l).toLinearMap.toAddMonoidHom) δ ha

include hU hK he in
/-- In a class expansion the same coefficient belongs to `I - R`, even when
integrability of `I` and of `R` separately is unavailable. -/
theorem coefficient_zero_of_expansion [MeasurableSpace Λ] (m : Measure Λ)
    (ha : AbsoluteConvergence μ hm U S K χ z f hf (measurable_height p) m)
    (I R : Λ → ℂ) (hI : ∀ l, I l = δ * (∑' E, Fₑ E l) + R l) :
    Integrable (I - R) m ∧
      HasSum (fun E => δ * ∫ l, Fₑ E l ∂m)
        (coefficient m (fun l => (p l).toLinearMap.toAddMonoidHom) (I - R) 0) := by
  have h : I - R = N := by
    funext l
    exact sub_eq_iff_eq_add.mpr
      ((separation hG p x₀ θa hsmooth ν L V c U finf fs hf hU hK he I R hI l).2)
  rw [h]
  exact coefficient_zero hG p x₀ θa hsmooth ν L V c U finf fs hf hU hK he m ha

end Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedFourier
