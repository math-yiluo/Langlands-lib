import Langlands.TraceFormula.TwistedDiscrete.SpecializationStatement
import Langlands.TraceFormula.TwistedDiscrete.FiniteRankProof
import Langlands.TraceFormula.TwistedDiscrete.DiscreteTwistedTraceProof

/-! # Twisted discrete trace on the canonical automorphic quotient -/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme

namespace Langlands.TraceFormula.TwistedDiscrete

/-- An integrable test acts in the bicommutant of the canonical right regular representation. -/
theorem canonicalIntegratedAction_mem_bicommutant
    {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (f : AdelicGroupPoints F G → ℂ)
    (hf : Integrable f (Measure.haar : Measure (AdelicGroupPoints F G))) :
    IsInBicommutant (canonicalL2RightAction F G centralSplitTorusCharacter hG)
      (canonicalIntegratedAction F G hG f hf) := by
  intro Y hY
  apply ContinuousLinearMap.ext
  intro x
  have hi := isometricActionIntegrand_integrable Measure.haar (canonicalL2BoundedRightAction hG)
    (norm_canonicalL2RightAction hG)
    (fun v => (continuous_canonicalL2RightAction_orbit hG v).aestronglyMeasurable) f hf x
  change canonicalIntegratedAction F G hG f hf (Y x) = Y (canonicalIntegratedAction F G hG f hf x)
  rw [L2Factorization.canonicalIntegratedAction_apply, L2Factorization.canonicalIntegratedAction_apply,
    ← Y.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with g
  rw [map_smul]
  exact congrArg (fun v => f g • v) (hY g x).symm

/-- The canonical twist is covariant, and finite rank on the discrete part gives the trace
sum over fixed isotypic parts and finite support on all isotypic parts. -/
theorem canonicalTwist : CanonicalTwistStatement := by
  intro F _ _ G _ _ hG θ hN hC hR hθν
  let ρ := canonicalL2RightAction F G centralSplitTorusCharacter hG
  let U := canonicalTwistIsometry F G hG θ hN hC hR hθν
  have hU : TwistCovariant ρ θ.toMulEquiv 1 U := by
    intro g x
    change ρ (θ g) (U x) = (1 : ℂ) • U (ρ g x)
    rw [one_smul]
    exact (canonicalTwistIsometry_rightAction F G hG θ hN hC hR hθν g x).symm
  refine ⟨hU, ?_⟩
  intro f hf
  have hX := canonicalIntegratedAction_mem_bicommutant hG f hf
  refine ⟨hX, ?_⟩
  intro hfin
  rw [canonicalTwistedIntegratedAction_eq]
  obtain ⟨htc, hsupport, -⟩ := finiteRankStatement ρ (norm_canonicalL2RightAction hG)
    θ.toMulEquiv 1 U hU _ hX hfin
  exact ⟨htc, (discreteTwistedTrace ρ (norm_canonicalL2RightAction hG)
    θ.toMulEquiv 1 U hU _ hX).1 htc, hsupport⟩

end Langlands.TraceFormula.TwistedDiscrete
