import Langlands.TraceFormula.TwistedDiscrete.AdaptedFrame
import Langlands.Global.AdelicIrreducibleSubrepresentationFiniteVectorAutomorphyProof
import Langlands.Representation.Archimedean.CompactSmoothFiniteDensity

/-! # Density of elliptic coefficient eigenrows on the discrete part -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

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
local notation "I∞" => 𝓘(ℝ, smoothModel F d)

/-- Smooth vectors whose compact orbit has finite-dimensional span. -/
def compactSmoothSet (hs : SmoothOfRelativeDimension d G.X.hom) (K : Subgroup M)
    (R : M →* (V →L[ℂ] V)) : Set V :=
  {x | x ∈ smoothDomain hs R ∧ IsFiniteVector
    (restrictedRepresentation R (⟨K.subtype, continuous_subtype_val⟩ : K →ₜ* M)) x}

/-- Approximation by compact-finite smooth vectors in the given Hilbert norm. -/
theorem dense_compactSmoothSet (hs : SmoothOfRelativeDimension d G.X.hom)
    (hG : IsConnectedReductive G) (hK : IsCompact (K : Set M))
    (R : M →* (V →L[ℂ] V)) (hn : ∀ a x, ‖R a x‖ = ‖x‖)
    (hc : ∀ x : V, Continuous fun a => R a x) : Dense (compactSmoothSet hs K R) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : SecondCountableTopology K := Topology.IsInducing.subtypeVal.secondCountableTopology
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let r : K →ₜ* M := ⟨K.subtype, continuous_subtype_val⟩
  let C := K.map ιi
  let j : K →* C := ((ιi).comp K.subtype).codRestrict C fun k => ⟨k, k.property, rfl⟩
  have hj : Continuous j := ((ofInfinite F G).continuous.comp continuous_subtype_val).subtype_mk _
  have hinj : Function.Injective j := by
    intro a b h
    have he : ofInfinite F G a = ofInfinite F G b := congrArg Subtype.val h
    exact Subtype.ext (by simpa only [infinite_ofInfinite] using congrArg (infinite F G) he)
  have hC : ∀ c ∈ C, finite F G c = 1 := by
    rintro _ ⟨a, _, rfl⟩
    exact finite_ofInfinite F G a
  obtain ⟨N, φ, hφ⟩ := affineLinearEmbeddingStatement_viaCorepresented F G
    (inferInstance : IsAffineHom G.X.hom) (inferInstance : LocallyOfFiniteType G.X.hom)
  let : IsClosedImmersion φ.hom.hom.left := hφ
  have hd := dense_finiteSmoothVectors (𝔤 := smoothModel F d) R r (Measure.haar : Measure K)
    ((archimedeanMatrixRepresentation F G φ C).comp j)
    (fun x => (continuous_archimedeanMatrixRepresentation F G φ C x).comp hj)
    ((archimedeanMatrixRepresentation_injective F G φ C hC).comp hinj)
  have hd' := integratedIsometricSmoothDensity (smoothModel F d) M V Measure.haar R hn
    (fun x => (hc x).stronglyMeasurable.aestronglyMeasurable) hc
  intro x
  refine closure_minimal ?_ isClosed_closure (hd' x)
  intro y hy
  let u := (toSmooth I∞ R).symm ⟨y, hy⟩
  let p := derivativeCLM I∞ R []
  have he (z) : p z = (toSmooth I∞ R z : V) := by
    unfold p
    rw [derivativeCLM_apply]
    rfl
  have he' : p u = y := by simp only [he, u, LinearEquiv.apply_symm_apply]
  rw [← he']
  refine closure_mono ?_ (mem_closure_image p.continuous.continuousAt (hd u))
  rintro _ ⟨z, hz, rfl⟩
  rw [he]
  exact ⟨(toSmooth I∞ R z).property, hz⟩

/-- A compact-finite smooth vector of an irreducible summand lies in the
algebraic span of the ambient eigenrows for the adapted family. -/
theorem AdaptedFrame.compactSmooth_mem (hX : AdaptedFrame hs K X J)
    (hG : IsConnectedReductive G) (π : A →* (V →L[ℂ] V))
    (hu : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ) (hirr : IsTopologicallyIrreducible π)
    {ρ : Representation ℂ A E} (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖) (j : V →ₗᵢ[ℂ] E)
    (hj : ∀ (a : M) (x : V), j (π (ιi a) x) = ρ (ιi a) (j x))
    (y : V) (hy : y ∈ compactSmoothSet hs K (π.comp ιi)) :
    j y ∈ ⨆ s, smoothEigenblock hs X ρ s := by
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
  have ht := hX.stable hG π hu hirr W hw hk
  exact le_smoothEigenblocks X hρ j (π := R) hj W hw ht ⟨y, self_mem_orbitSpan σ y, rfl⟩

/-- Density in the discrete part for every norm-preserving representation
with continuous infinite orbits. No finite-level condition is imposed. -/
theorem AdaptedFrame.discretePart_le (hX : AdaptedFrame hs K X J)
    (hG : IsConnectedReductive G) (hK : IsCompact (K : Set M)) [CompleteSpace E]
    {ρ : Representation ℂ A E} (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
    (hc : ∀ y : E, Continuous fun a : M => ρ (ιi a) y) :
    discretePart ρ ≤ (⨆ s, smoothEigenblock hs X ρ s).topologicalClosure := by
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
  change W.subtypeₗᵢ v ∈ closure ((⨆ s, smoothEigenblock hs X ρ s : Submodule ℂ E) : Set E)
  refine closure_mono ?_ (mem_closure_image W.subtypeₗᵢ.continuous.continuousAt (hd v))
  rintro _ ⟨x, hx, rfl⟩
  exact hX.compactSmooth_mem hG π hu hirr hρ W.subtypeₗᵢ (fun _ _ => rfl) x hx

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
