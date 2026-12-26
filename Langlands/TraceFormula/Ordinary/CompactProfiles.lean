import Langlands.TraceFormula.Ordinary.CompactInduction
import Langlands.TraceFormula.Ordinary.CocharacterFrame
import Langlands.Analysis.TraceClassHilbertSchmidtProof

/-! # Finite profiles from compact tests on the canonical discrete spectra -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.PositiveRealTorus Langlands.Global.RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions Langlands.CompactIwasawa
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Stabilization.Geometric

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete

universe w
variable {F : Type} [Field F] [NumberField F]

section

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {hG : IsConnectedReductive G} {d : ℕ}

local notation "Disc" => discreteSpectrum F G hG
local notation "L²" => Lp ℂ 2 (canonicalMeasure F G)
local notation "hn" => norm_canonicalL2RightAction hG
local notation "hc" => continuous_canonicalL2RightAction_orbit hG

/-- The full trace-class assertion on the discrete spectrum implies compactness. -/
theorem canonicalCompactTests_of_traceClass (h : CanonicalDiscreteTraceClass hG) :
    CanonicalCompactTests hG := fun f =>
  hilbertSchmidtCompact _ _ _ (traceClassHilbertSchmidt _ _ (h f.val f.property f.integrable))

/-- View the compressed test as a map into the ambient canonical quotient. -/
theorem CanonicalCompactTests.into_ambient (h : CanonicalCompactTests hG) :
    CompactTestsOn (hn) (hc) (Disc) := by
  intro f
  have he : (smoothAverage (hn) (hc) f).comp (Disc).subtypeL =
      (Disc).subtypeL.comp (canonicalDiscreteIntegratedAction F G hG f.val f.integrable) := by
    apply ContinuousLinearMap.ext
    intro x
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      smoothAverage, integratedOperator_apply]
    exact (coe_canonicalDiscreteIntegratedAction f.val f.integrable x).symm
  rw [he]
  exact (h f).clm_comp (Disc).subtypeL

/-- Restriction of the compact discrete average to its intersection with any subspace. -/
theorem CanonicalCompactTests.averagesOn (h : CanonicalCompactTests hG)
    (hs : SmoothOfRelativeDimension d G.X.hom) (S : Submodule ℂ L²) :
    CompactAveragesOn (hn) (hc) S := by
  intro f hf
  have ha := CompactTestsOn.average (hn) (hc) hs (W := Disc)
    (Submodule.isClosed_topologicalClosure _) (discretePart_invariant _ (hn)) h.into_ambient f hf
  let J := (S ⊓ Disc).subtypeL.codRestrict (Disc) (fun x => x.property.2)
  exact ha.comp_clm J

namespace DiscreteComponent

variable [IsAffineHom G.X.hom] (D : DiscreteComponent.{w} F G)

/-- Compact test operators for the group and just the Levis carrying regular classes. -/
def CompactDiscreteTests : Prop :=
  CanonicalCompactTests D.data.induction.hG ∧
    ∀ i : D.data.Pair, CanonicalCompactTests (D.data.geometry.P i.1).r.isCompatible.levi.isConnectedReductive

theorem compactInducingTests_of_leviTests
    (hp : ∀ i : D.data.Pair,
      CanonicalCompactTests (D.data.geometry.P i.1).r.isCompatible.levi.isConnectedReductive) :
    D.CompactInducingTests :=
  fun i f => compact_inducedTestOperator (D.data.geometry.P i.1)
    (D.data.terms.source i.1).right (hp i) f

/-- Compactness on the canonical quotients suffices at every radius. -/
theorem finiteProfiles_of_compactDiscreteTests (hC : HasCocharacterBasis D.data.frame)
    (hK : IsMaximalCompact D.A.D.K) (ht : D.CompactDiscreteTests) (t : ℝ) : D.FiniteProfiles t := by
  obtain ⟨_, _, _, hZ, hB⟩ := hC.exists_adapted D.data.induction.hG hK
  exact D.finiteProfiles_of_compactAverages hZ hB
    (ht.1.averagesOn D.data.induction.hsmooth _)
    (D.compactInducingAverages_of_tests (D.compactInducingTests_of_leviTests ht.2)) t

end DiscreteComponent
end

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  componentAffineHom

variable {G : GlobalKGroup F} (D : DiscreteSystem.{w} G)

/-- The same hypotheses work for all levels and all central tests of the K-group. -/
theorem DiscreteSystem.estimated_of_compactDiscreteTests
    (hC : ∀ i, HasCocharacterBasis (D.component i).data.frame)
    (hK : ∀ i, IsMaximalCompact (D.component i).A.D.K)
    (ht : ∀ i, (D.component i).CompactDiscreteTests)
    (t : ℝ) (L : D.Level) (f : L.Tests) : L.Estimated t f :=
  D.estimated_of_finiteProfiles t (fun i =>
    (D.component i).finiteProfiles_of_compactDiscreteTests (hC i) (hK i) (ht i) t) L f

end Langlands.TraceFormula.Ordinary
