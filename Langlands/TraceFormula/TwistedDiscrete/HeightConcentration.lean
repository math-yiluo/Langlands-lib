import Langlands.TraceFormula.TwistedDiscrete.FrameKernels
import Langlands.Automorphic.GroupSchemePositiveMatrixEmbedding
import Langlands.Automorphic.GroupSchemeActualDifferential

/-! # Ordinary height concentration and the centrally twisted spectrum -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
open scoped Manifold ContDiff Matrix.Norms.Operator
open Langlands.Geometry.Manifold Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  (hG : IsConnectedReductive G)
local notation "H" => AdelicGroupPoints F G
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "μ" => canonicalMeasure F G
local notation "E" => Lp ℂ 2 μ
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "I∞" => 𝓘(ℝ, smoothModel F d)
local notation "IC" => 𝓘(ℝ, ℂ)

/-- Polynomial localization of ordinary discrete eigenrows at each compact open level,
with a common choice of matrix embedding. -/
def CanonicalHalfMass (hs : SmoothOfRelativeDimension d G.X.hom) (X : Fin n → smoothModel F d) :
    Prop :=
  ∃ (N : ℕ) (r : MatrixRepresentation G (Fin N)), 0 < N ∧ IsClosedSubgroup r ∧
    ∀ U : OpenSubgroup Hf, IsCompact (U : Set Hf) →
      HalfMassAtHeight hs (normOneTangent hs hG ∘ X) π₀ U r

theorem canonicalHalfMass_of_compact [CompactSpace (CanonicalQuotient F G)] :
    CanonicalHalfMass hG hs X := by
  obtain ⟨_, r, hr, -⟩ := InfinitePlaceGroupPoints.exists_closedMatrixRealization G hG
  obtain ⟨N, r', hN, hr', -⟩ := exists_positiveMatrixEmbedding_of_isClosedSubgroup r hr hs
    (adelicDifferentialCommutator_of_smooth F G hs)
  exact ⟨N, r', hN, hr', fun _ _ => halfMassAtHeight_of_compact hN hr'⟩

variable {hG} {ρ : Representation ℂ (AdelicGroupPoints F G) (Lp ℂ 2 (canonicalMeasure F G))}
  {K : Subgroup (InfiniteAdelicGroupPoints F G)} {J : Finset (Fin n)}
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}

/-- The two second derivatives agree whenever the coefficients agree on the
norm-one group. The flow stays inside this group for all real times. -/
theorem orbitD_twice_eq_of_normOne {Y : smoothModel F d} (hY : NormOneDirection hs Y)
    {f g : M → ℂ} (h : ∀ a, ofInfinite F G a ∈ normOneSubgroup F G → f a = g a)
    (hfg : let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
           let := smoothChartedSpace F G hs
           ContMDiff I∞ IC ∞ f ∧ ContMDiff I∞ IC ∞ g) :
    orbitD hs Y (orbitD hs Y f) 1 = orbitD hs Y (orbitD hs Y g) 1 := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  obtain ⟨_, π, hπ, -⟩ := InfinitePlaceGroupPoints.exists_closedMatrixRealization_of_finiteType G
    inferInstance inferInstance
  obtain ⟨c, hc, hc0, hadd, hcY, hnorm⟩ := normOneTangentFlow F G π hs hπ Y hY
  have heY : (mfderiv 𝓘(ℝ, ℝ) I∞ c 0 (1 : ℝ) : GroupLieAlgebra I∞ M) = Y := hcY
  have diff (u : M → ℂ) (hu : ContMDiff I∞ IC ∞ u) :
      deriv (fun t => u (c t)) = fun t => orbitD hs Y u (c t) := by
    funext t
    have hd := hasDerivAt_mul_smoothOneParameter c hc hc0 hadd u hu 1 t
    simp only [one_mul, heY] at hd
    exact hd.deriv
  have step (u : M → ℂ) (hu : ContMDiff I∞ IC ∞ u) :
      orbitD hs Y (orbitD hs Y u) 1 = deriv (deriv (fun t => u (c t))) 0 := by
    have hd : ContMDiff I∞ IC ∞ (orbitD hs Y u) := contMDiff_groupDirectionalValue I∞ Y hu
    simp only [diff u hu, diff _ hd, hc0]
  have he : (fun t => f (c t)) = fun t => g (c t) := funext fun t => h _ (hnorm t)
  rw [step _ hfg.1, step _ hfg.2, he]

/-- Projecting the group variable recovers the ordinary weak coefficients.
Along norm-one directions, the elliptic eigenvalue is unchanged. -/
theorem AgreesOnNormOne.smoothEigenrow (ha : AgreesOnNormOne hG ρ)
    (hX : ∀ i, NormOneDirection hs (X i)) {y : E} {s : ℂ} (hy : SmoothEigenrow hs X ρ y s) :
    SmoothEigenrow hs X π₀ y s := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  have hsm (v : E) : ContMDiff I∞ IC ∞ (twistedOrbit π₀ 1 y v) := by
    have he : twistedOrbit π₀ 1 y v = twistedOrbit ρ 1 y v ∘ normOneInf hG := by
      funext a
      have hp : ρ (ofInfinite F G (normOneInf hG a)) v = π₀ (ofInfinite F G a) v := by
        refine (congrArg (fun g => ρ g v) ((normOneInf_smooth hs hG).2 a).symm).trans ?_
        exact (ha _ (RestrictionSplitCentre.canonicalNormOneProjection hG (ofInfinite F G a)).property v).trans
          (canonical_action_projection hG _ v)
      simp only [Function.comp_apply, twistedOrbit, MonoidHom.one_apply, hp]
    rw [he]
    exact (hy.1 v).comp (normOneInf_smooth hs hG).1
  refine ⟨hsm, fun v => Eq.trans ?_ (hy.2 v)⟩
  have he (a : M) (ha' : ofInfinite F G a ∈ normOneSubgroup F G) :
      twistedOrbit π₀ 1 y v a = twistedOrbit ρ 1 y v a := by
    rw [twistedOrbit, twistedOrbit, ha _ ha' v]
  rw [ellipticValue, ellipticValue, he 1 (by rw [map_one]; exact Subgroup.one_mem _)]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun i _ =>
    orbitD_twice_eq_of_normOne (hX i) he ⟨hsm v, hy.1 v⟩)

variable {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  (B : Datum hG A)

/-- The central character twist preserves the discrete part as a subspace of `L²`. -/
theorem Datum.discretePart_action : discretePart B.action = discretePart π₀ := by
  simp only [discretePart, Datum.action, isIrreducibleSubrepresentation_characterTwist_iff]

/-- A twisted discrete eigenblock embeds by the identity into the ordinary one. -/
theorem Datum.discreteEigenblock_le (hU : IsCompact (U : Set Hf))
    (hX : ∀ i, NormOneDirection hs (X i)) (s : ℂ) :
    discreteEigenblock hs X B.action U s ≤ discreteEigenblock hs X π₀ U s := by
  intro y hy
  refine ⟨⟨B.discretePart_action ▸ hy.1.1, ?_⟩, B.agreesOnNormOne.smoothEigenrow hX hy.2⟩
  intro k hk
  have hn := compactSubgroup_le_normOneSubgroup F G (finiteLevel U) (finiteLevel_compact hU) hk
  exact (B.agreesOnNormOne k hn y).symm.trans (hy.1.2 k hk)

/-- Concentration for the ordinary spectrum gives the same bound for all central twists. -/
theorem Datum.halfMassAtHeight (hU : IsCompact (U : Set Hf))
    {N : ℕ} {r : MatrixRepresentation G (Fin N)}
    (h : HalfMassAtHeight hs (normOneTangent hs hG ∘ X) π₀ U r) :
    HalfMassAtHeight hs (normOneTangent hs hG ∘ X) B.action U r := by
  obtain ⟨L, hL, c, hc⟩ := h
  refine ⟨L, hL, c, fun R hR s hS y hy => hc R hR s hS y ?_⟩
  exact B.discreteEigenblock_le hU (fun i => normOneTangent_direction hs hG (X i)) s hy

/-- The ordinary spectrum counted in the projected frame. -/
def AdaptedFrame.canonicalSpectrum (hX : AdaptedFrame hs K X J) (hK : IsCompact (K : Set M))
    (hm : CanonicalHalfMass hG hs X) : CountedDiscreteSpectrum hs π₀ :=
  hX.countedSpectrumOfHeight hK (show AgreesOnNormOne hG π₀ from fun _ _ _ => rfl)
    (norm_canonicalL2RightAction hG)
    (fun y => (continuous_canonicalL2RightAction_orbit hG y).comp (ofInfinite F G).continuous)
    hm.choose_spec.choose_spec.1 hm.choose_spec.choose_spec.2.1
    (fun _ hU => hasFrameKernels_of_span hs hX.1 hU) hm.choose_spec.choose_spec.2.2

theorem AdaptedFrame.canonicalSpectrum_X (hX : AdaptedFrame hs K X J) (hK : IsCompact (K : Set M))
    (hm : CanonicalHalfMass hG hs X) :
    ((hX.canonicalSpectrum hK hm).X : Fin n → smoothModel F d) = normOneTangent hs hG ∘ X := rfl

/-- The normalized twist counted from the ordinary height estimate alone. -/
def Datum.countedSpectrum (hX : AdaptedFrame hs K X J) (hK : IsCompact (K : Set M))
    (hm : CanonicalHalfMass hG hs X) : CountedDiscreteSpectrum hs B.action :=
  hX.countedSpectrumOfHeight hK B.agreesOnNormOne B.norm_action
    (fun y => ((continuous_subtype_val.comp B.continuous_ξ).smul
      (continuous_canonicalL2RightAction_orbit hG y)).comp (ofInfinite F G).continuous)
    hm.choose_spec.choose_spec.1 hm.choose_spec.choose_spec.2.1
    (fun _ hU => hasFrameKernels_of_span hs hX.1 hU)
    (fun U hU => B.halfMassAtHeight hU (hm.choose_spec.choose_spec.2.2 U hU))

theorem Datum.countedSpectrum_X (hX : AdaptedFrame hs K X J) (hK : IsCompact (K : Set M))
    (hm : CanonicalHalfMass hG hs X) :
    ((B.countedSpectrum hX hK hm).X : Fin n → smoothModel F d) = normOneTangent hs hG ∘ X := rfl

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
