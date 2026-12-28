import Langlands.TraceFormula.Ordinary.HolomorphicTruncations
import Langlands.Global.UniformGrowthTruncation
import Langlands.Analysis.Meromorphic.HolomorphicSamples

/-! Finiteness via holomorphic systems in spaces of uniform growth. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj InnerProductSpace Classical TensorProduct
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.Global.RestrictionSplitCentre Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.InfiniteAdelicGroupPoints

namespace Langlands.TraceFormula.Ordinary

open TwistedDiscrete TwistedDiscrete.NormalizedDiscrete
open Langlands.Analysis.SeveralComplex

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅)) {d r a : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {rho : MatrixRepresentation G (Fin r)}

local notation "Δ" => simpleRelativeRoots i ν
local notation "Q" => NormOneRationalQuotient F G
local notation "m" => normOneRationalQuotientHaarMeasure F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "P₁" => canonicalNormOnePullback hG

open scoped Manifold
open Langlands.Analysis.Meromorphic

variable (atlas : NormOneLieAtlas F G hs a) (hcalc : AdelicDifferentialCommutator F G hs)
  (hr : 0 < r) (hrho : IsClosedSubgroup rho) (R : ℝ) (L : Subgroup (FiniteAdelicGroupPoints F G))

local notation "W" => UniformGrowthFrechetSpace F G rho hs hcalc hr hrho R L
local notation "value" => UniformGrowthFrechetSpace.toFun F G rho hs hcalc hr hrho R L

include atlas hν in
/-- Truncation converts continuous linear tests on growth vectors into the Gram
matrices of the corresponding projected vectors. -/
theorem hasHolomorphicTruncations_of_samples
    (ho : IsOpen (L : Set (FiniteAdelicGroupPoints F G)))
    (hc : IsCompact (L : Set (FiniteAdelicGroupPoints F G)))
    (v : V T) (hv : ∀ β ∈ Δ, 0 < eval T β v) {e : ℕ → E} {f : ℕ → W}
    (he : ∀ n, (P₁ (e n) : Q → ℂ) =ᵐ[m] normOneRationalRestriction (value (f n)))
    (hf : HasHolomorphicSamples f) : HasHolomorphicTruncations hG hi D hK hρ v e := by
  obtain ⟨s, U, hU, p, z, hz, htest⟩ := hf
  refine ⟨s, U, hU, p, z, hz, ?_⟩
  obtain ⟨c, h⟩ := exists_uniformGrowthTruncation hG hi hν D hK hρ atlas hcalc rho hr hrho R L ho hc
  have hdeep (β : characterLattice T) (hβ : β ∈ simpleFinset ν hG hi) :
      ∀ᶠ j : ℕ in atTop, c < eval T β ((j : ℝ) • v) := by
    have ht := tendsto_natCast_atTop_atTop.const_mul_atTop (hv β ((mem_simpleFinset hG hi).mp hβ))
    simpa only [map_smul, smul_eq_mul, mul_comm] using ht.eventually (eventually_gt_atTop c)
  filter_upwards [(eventually_all_finset (simpleFinset ν hG hi)).mpr hdeep] with t ht
  intro S hS htr
  obtain ⟨B, hB⟩ := h ((t : ℝ) • v) fun β hβ => ht β ((mem_simpleFinset hG hi).mpr hβ)
  have hproj (n : ℕ) : P₁ (S.starProjection (e n)) = B (f n) := by
    have hcont : Continuous (value (f n)) :=
      (f n : uniformGrowthLevelSubmodule F G rho hs hcalc R L).val.val.property
    have hinv : IsLocallyBoundedInvariant (rationalSubgroup F G) (value (f n)) := by
      refine ⟨hcont.measurable, fun C hC => hC.exists_bound_of_continuousOn hcont.continuousOn, ?_⟩
      rintro _ ⟨u, rfl⟩ g
      exact evaluate_rational_mul F G _ u g
    apply Lp.ext
    filter_upwards [htr.apply_restriction hν hinv (he n), hB (f n)] with q hq hq'
    rw [hq, hq', normOneTruncation_restrict hG hi D hK hρ hν]
    rfl
  have heq : (fun n j => ⟪S.starProjection (e j), S.starProjection (e n)⟫_ℂ) =
      fun n j => ⟪B (f j), B (f n)⟫_ℂ := by
    funext n j
    rw [← (P₁).inner_map_map, hproj, hproj]
  rw [heq]
  exact htest (fun j => (innerSL ℂ (B (f j))).comp B)

variable {s : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin s → ℂ) M]
  [IsManifold 𝓘(ℂ, Fin s → ℂ) 1 M] {I : Type}

/-- Locally over the compact parameter set the vectors have representatives
from a system of finite type. The growth exponent may depend on the neighborhood. -/
def HasFiniteTypeRepresentatives (C : Set M) (x : I → M) (e : I → E) : Prop :=
  IsCompact C ∧ (∀ j, x j ∈ C) ∧ ∀ p ∈ C, ∃ (U : Set M) (R' : ℝ)
    (A : M → Set (UniformGrowthFrechetSpace F G rho hs hcalc hr hrho R' L)),
    IsOpen U ∧ p ∈ U ∧ IsFiniteTypeOn 𝓘(ℂ, Fin s → ℂ) A U ∧
    ∀ j, x j ∈ U → ∃ f ∈ A (x j), (P₁ (e j) : Q → ℂ) =ᵐ[m]
      normOneRationalRestriction (UniformGrowthFrechetSpace.toFun F G rho hs hcalc hr hrho R' L f)

include hK hρ atlas in
/-- A compact parameter set with local finite-type growth representatives
suffices for finiteness under the varying constant-term bounds. -/
theorem finite_of_finiteTypeRepresentatives [FirstCountableTopology M]
    (hmax : IsMaximalCompactSubgroup F G K)
    (hKs : ∀ J : ArthurTruncation.StandardIndex hG hi ν,
      IsIwasawaCompact (Standard.parabolicHom i ν J.roots) K)
    (hpos : ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      IsSiegelAlgebraicSetup F G T i ν T₀ j → IsPositiveTorusCompatible F G T i ν T₀ j K)
    (ho : IsOpen (L : Set (FiniteAdelicGroupPoints F G)))
    (hc : IsCompact (L : Set (FiniteAdelicGroupPoints F G)))
    (v : V T) (hv : ∀ β ∈ Δ, 0 < eval T β v) {e : I → E} (he : Orthonormal ℂ e)
    (hdata : VaryingConstantTerms hG hi hν D K hs rho v e)
    {C : Set M} {x : I → M} (hf : HasFiniteTypeRepresentatives (s := s) hG hcalc hr hrho L C x e) :
    Finite I := by
  by_contra! hI
  let u := Infinite.natEmbedding I
  obtain ⟨hC, hx, hloc⟩ := hf
  obtain ⟨p, hp, σ, hσ, hlim⟩ := hC.tendsto_subseq (x := x ∘ u) (fun n => hx (u n))
  obtain ⟨U, R', A, hU, hpU, hA, hrep⟩ := hloc p hp
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (hU.mem_nhds hpU))
  let w := fun n : ℕ => u (σ (n + N))
  have hw : Function.Injective w := by
    intro n j h
    exact Nat.add_right_cancel (hσ.injective (u.injective h))
  have hlim' : Tendsto (x ∘ w) atTop (nhds p) := hlim.comp (tendsto_add_atTop_nat N)
  choose f hf heq using fun n => hrep (w n) (hN (n + N) (Nat.le_add_left _ _))
  obtain ⟨N', hsamp⟩ := hA.hasHolomorphicSamples hU hpU hlim' (Eventually.of_forall hf)
  let y := fun n : ℕ => w (n + N')
  have hy : Function.Injective y := by
    intro n j h
    exact Nat.add_right_cancel (hw h)
  have han : HasHolomorphicTruncations hG hi D hK hρ v (e ∘ y) :=
    hasHolomorphicTruncations_of_samples hG hi hν D hK hρ atlas hcalc hr hrho R' L ho hc
      v hv (fun n => heq (n + N')) hsamp
  obtain ⟨b, q, hdata⟩ := hdata
  exact not_orthonormal_of_holomorphicTruncations hG hi hν D hK hρ hmax hKs hpos hrho v hv
    ⟨b, q, fun n => hdata (y n)⟩ han (he.comp y hy)

end Langlands.TraceFormula.Ordinary
