import Langlands.TraceFormula.TwistedDiscrete.NormOneFrame
import Langlands.TraceFormula.TwistedDiscrete.DiscreteEigenrowDensity
import Langlands.TraceFormula.TwistedDiscrete.DiscreteEigenrows

/-! # From norm-one elliptic density to the counted discrete spectrum -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped Classical CategoryTheory.MonObj InnerProductSpace Manifold ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Analysis Langlands.FiniteVectors
open Langlands.Archimedean Langlands.Archimedean.CompactSmoothFiniteDensity
open Langlands.Archimedean.DerivativeSmoothVectors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {K : Subgroup (InfiniteAdelicGroupPoints F G)}
  {X : Fin n → smoothModel F d} {J : Finset (Fin n)}
  {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "A" => AdelicGroupPoints F G
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "ιi" => ContinuousMonoidHom.toMonoidHom (ofInfinite F G)
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "I∞" => 𝓘(ℝ, smoothModel F d)

/-- A compact-finite smooth vector of an irreducible summand lies in the
algebraic span of the ambient eigenrows for the projected adapted family. -/
theorem AdaptedFrame.compactSmooth_mem_normOne (hG : IsConnectedReductive G)
    (hX : AdaptedFrame hs K X J) (hK : IsCompact (K : Set M)) (π : A →* (V →L[ℂ] V))
    (hu : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ) (hirr : IsTopologicallyIrreducible π)
    {ρ : Representation ℂ A E} (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖) (j : V →ₗᵢ[ℂ] E)
    (hj : ∀ (a : M) (x : V), j (π (ιi a) x) = ρ (ιi a) (j x))
    (y : V) (hy : y ∈ compactSmoothSet hs K (π.comp ιi)) :
    j y ∈ ⨆ s, smoothEigenblock hs (normOneTangent hs hG ∘ X) ρ s := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let R := π.comp ιi
  let σ := restrictedRepresentation R (⟨K.subtype, continuous_subtype_val⟩ : K →ₜ* M)
  let W := orbitSpan σ y
  have : FiniteDimensional ℂ W := hy.2
  have hw : W ≤ smoothDomain hs R := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact Langlands.Archimedean.isSmoothVector_apply I∞ R hy.1 k.val
  have hk : ∀ k ∈ K, ∀ w ∈ W, π (ιi k) w ∈ W := by
    intro k hk w hw
    exact (orbitSubrepresentation σ y).apply_mem_toSubmodule ⟨k, hk⟩ hw
  have ht := hX.normOne_stable hG hK π hu hirr W hw hk
  exact le_smoothEigenblocks (normOneTangent hs hG ∘ X) hρ j (π := R) hj W hw ht
    ⟨y, self_mem_orbitSpan σ y, rfl⟩

/-- Density in the discrete part for every norm-preserving representation
with continuous infinite orbits. No finite-level condition is imposed. -/
theorem AdaptedFrame.discretePart_le_normOne (hX : AdaptedFrame hs K X J)
    (hG : IsConnectedReductive G) (hK : IsCompact (K : Set M)) [CompleteSpace E]
    {ρ : Representation ℂ A E} (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
    (hc : ∀ y : E, Continuous fun a : M => ρ (ιi a) y) :
    discretePart ρ ≤ (⨆ s, smoothEigenblock hs (normOneTangent hs hG ∘ X) ρ s).topologicalClosure := by
  refine discretePart_le_of_forall_le ρ (Submodule.isClosed_topologicalClosure _) ?_
  intro W hW
  let : CompleteSpace W := hW.1.completeSpace_coe
  let R := boundedAction ρ hρ
  have hW' : IsIrreducibleSubrepresentation
      (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp R) W := hW
  let π := invariantSubmoduleRepresentation R W (fun g v => hW'.2.2.1 g v v.property)
  have hirr : IsTopologicallyIrreducible π := irreducible_invariantSubmodule R W hW'
  have hu : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ :=
    fun g x y => inner_map_map_of_norm hρ g x.val y.val
  have hd := dense_compactSmoothSet hs hG hK (π.comp ιi)
    (fun a y => hρ (ιi a) y.val) (fun y => (hc y.val).subtype_mk _)
  intro y hy
  let v : W := ⟨y, hy⟩
  change W.subtypeₗᵢ v ∈ closure
    ((⨆ s, smoothEigenblock hs (normOneTangent hs hG ∘ X) ρ s : Submodule ℂ E) : Set E)
  refine closure_mono ?_ (mem_closure_image W.subtypeₗᵢ.continuous.continuousAt (hd v))
  rintro _ ⟨x, hx, rfl⟩
  exact hX.compactSmooth_mem_normOne hG hK π hu hirr hρ W.subtypeₗᵢ (fun _ _ => rfl) x hx

/-- For a projected adapted family the only additional analytic hypothesis
needed for a counted resolution is a polynomial estimate at each level. -/
def AdaptedFrame.countedSpectrum (hG : IsConnectedReductive G) (hX : AdaptedFrame hs K X J)
    (hK : IsCompact (K : Set M)) [CompleteSpace E] {ρ : Representation ℂ A E}
    (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖) (hc : ∀ y : E, Continuous fun a : M => ρ (ιi a) y)
    (C : OpenSubgroup Hf → ℝ) (b : OpenSubgroup Hf → ℕ)
    (hcount : ∀ U : OpenSubgroup Hf, IsCompact (U : Set Hf) →
      EigenrowBound hs (normOneTangent hs hG ∘ X) ρ U (C U) (b U)) :
    CountedDiscreteSpectrum hs ρ :=
  CountedDiscreteSpectrum.of_dense (X := normOneTangent hs hG ∘ X) hρ
    (fun i => normOneTangent_direction hs hG (X i)) (hX.discretePart_le_normOne hG hK hρ hc)
    C b hcount

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
