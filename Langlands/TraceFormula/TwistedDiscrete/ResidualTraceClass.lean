import Langlands.TraceFormula.TwistedDiscrete.DiscreteTraceEstimate
import Langlands.TraceFormula.TwistedDiscrete.SplitEigenrowCount
import Langlands.Global.InfinitePlaceLeviIwasawaProof
import Langlands.Global.AdelicMaximalCompactFactors
import Langlands.Global.MaximalCompactProduct
import Langlands.GroupScheme.Rational.IdentityParabolic
import Langlands.TraceFormula.L2Factorization.AdelicSetting

/-! # The discrete trace class criterion and residual counting -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.CompactIwasawa Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  {K : Subgroup (InfiniteAdelicGroupPoints F G)} {J : Finset (Fin n)}
  (hG : IsConnectedReductive G)
local notation "H" => AdelicGroupPoints F G
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "dg" => (Measure.haar : Measure H)
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "Disc" => discreteSpectrum F G hG

/-- Trace class on the full ordinary discrete part of the canonical quotient. -/
def CanonicalDiscreteTraceClass : Prop :=
  ∀ (f : H → ℂ), IsAdelicTestFunction F G f → ∀ hf : Integrable f dg,
    IsTraceClass (canonicalDiscreteIntegratedAction F G hG f hf)


omit [LocallyOfFiniteType G.X.hom] in
include hG in
/-- The identity parabolic supplies the maximal compact at each infinite place. -/
theorem exists_compact_adaptedFrame (hs : SmoothOfRelativeDimension d G.X.hom) :
    ∃ (K : Subgroup M) (n : ℕ) (X : Fin n → smoothModel F d) (J : Finset (Fin n)),
      IsCompact (K : Set M) ∧ AdaptedFrame hs K X J := by
  classical
  choose L hL using fun v => InfinitePlaceGroupPoints.leviCompatibleIwasawaStatement
    F G hG G (𝟙 G) hG.isParabolicSubgroup_id G (𝟙 G) hG.isRationalLeviSubgroup_id v
  let K := (Subgroup.pi Set.univ L).comap (completions F G).toMonoidHom
  have hK : IsMaximalCompact K := (isMaximalCompact_comap_equiv (completions F G)).mpr
    (isMaximalCompact_pi L fun v => (hL v).1)
  obtain ⟨n, X, J, hX⟩ := exists_adaptedFrame hs hG hK
  exact ⟨K, n, X, J, hK.1, hX⟩

variable {hG}

/-- Compression gives the same integral in the ambient `L²` space, since the
integrand is already in the discrete part. -/
theorem coe_canonicalDiscreteIntegratedAction (f : H → ℂ) (hf : Integrable f dg) (x : Disc) :
    (canonicalDiscreteIntegratedAction F G hG f hf x : E) = ∫ g, f g • π₀ g (x : E) ∂dg := by
  have hi : Integrable (fun g => f g • π₀ g (x : E)) dg := by
    apply (hf.norm.mul_const ‖(x : E)‖).mono'
      (hf.aestronglyMeasurable.smul (continuous_canonicalL2RightAction_orbit hG _).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun g => by
      change ‖f g • π₀ g (x : E)‖ ≤ ‖f g‖ * ‖(x : E)‖
      rw [norm_smul, norm_canonicalL2RightAction hG]
  change (Disc).starProjection (∫ g, f g • π₀ g (x : E) ∂dg) = _
  rw [← (Disc).starProjection.integral_comp_comm hi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  exact Submodule.starProjection_eq_self_iff.mpr ((Disc).smul_mem _
    (discretePart_invariant π₀ (norm_canonicalL2RightAction hG) g _ x.property))

theorem CanonicalDiscreteTraceClass.tests (ht : CanonicalDiscreteTraceClass hG) :
    HasTraceClassTests hG (Disc) := by
  refine ⟨Submodule.isClosed_topologicalClosure _, fun f hf => ?_⟩
  have hi := CompactTest.integrable (⟨f, hf⟩ : CompactTest F G)
  exact ⟨_, ht f hf hi, coe_canonicalDiscreteIntegratedAction f hi⟩

/-- Trace class bounds the residual eigenrows of any spanning frame after
projection to the norm-one tangent space. -/
theorem CanonicalDiscreteTraceClass.residualCount (ht : CanonicalDiscreteTraceClass hG)
    (hs : SmoothOfRelativeDimension d G.X.hom)
    (hX : let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v;
      Submodule.span ℝ (Set.range X) = ⊤) : ResidualCount hG hs X := by
  intro U hU
  have ha : AgreesOnNormOne hG π₀ := fun _ _ _ => rfl
  obtain ⟨C, b, -, hc⟩ := ha.exists_eigenrowBoundOn (norm_canonicalL2RightAction hG)
    hU hs hX ht.tests
  refine ⟨C, b, fun R hR I _ e he _ hel => hc R hR I e he (fun i => ?_) hel⟩
  obtain ⟨s, -, hi⟩ := hel i
  exact hi.1.1

theorem CountedDiscreteSpectrum.canonicalTraceClass (R : CountedDiscreteSpectrum hs π₀) :
    CanonicalDiscreteTraceClass hG := by
  intro f hf hi
  have hρ := norm_canonicalL2RightAction hG
  have hm : ∀ x, AEStronglyMeasurable (fun g => π₀ g x) dg := fun x =>
    (continuous_canonicalL2RightAction_orbit hG x).aestronglyMeasurable
  have ht := R.isTraceClass (W := Disc) hρ hm (discretePart_invariant π₀ hρ) le_rfl ⟨f, hf⟩
  exact ht

/-- For an adapted frame the residual counting condition is equivalent to
ordinary discrete trace class for all adelic tests. -/
theorem residualCount_iff_canonicalTraceClass (hX : AdaptedFrame hs K X J)
    (hK : IsCompact (K : Set M)) : ResidualCount hG hs X ↔ CanonicalDiscreteTraceClass hG :=
  ⟨fun h => (h.canonicalSpectrum hX hK).canonicalTraceClass, fun h => h.residualCount hs hX.1⟩

/-- Relate a frame-free trace-class estimate to existence of a counted spectrum
at a prescribed smooth dimension. -/
theorem nonempty_countedSpectrum_iff_canonicalTraceClass (hs : SmoothOfRelativeDimension d G.X.hom) :
    Nonempty (CountedDiscreteSpectrum hs π₀) ↔ CanonicalDiscreteTraceClass hG := by
  refine ⟨fun ⟨R⟩ => R.canonicalTraceClass, fun h => ?_⟩
  obtain ⟨K, n, X, J, hK, hX⟩ := exists_compact_adaptedFrame hG hs
  exact ⟨(h.residualCount hs hX.1).canonicalSpectrum hX hK⟩

/-- Compact canonical quotients require no separate residual estimate. -/
theorem canonicalDiscreteTraceClass_of_compact [CompactSpace (CanonicalQuotient F G)] :
    CanonicalDiscreteTraceClass hG := by
  obtain ⟨d, hs⟩ := hG.exists_smoothOfRelativeDimension
  obtain ⟨K, n, X, J, hK, hX⟩ := exists_compact_adaptedFrame hG hs
  exact (hX.canonicalSpectrum hK (canonicalHalfMass_of_compact hG)).canonicalTraceClass

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
