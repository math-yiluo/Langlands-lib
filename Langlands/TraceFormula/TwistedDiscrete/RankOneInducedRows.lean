import Langlands.TraceFormula.TwistedDiscrete.RankOneBoundarySpectrum
import Langlands.TraceFormula.TwistedDiscrete.LowEigenblocks

/-! # Rank-one boundary rows in an auxiliary representation -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj InnerProductSpace Topology
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.ArthurTruncation Langlands.Global.ArthurParabolicSpaces
open Langlands.Global.AdelicSiegelFactors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  {K : Subgroup (AdelicGroupPoints F G)}
local notation "A" => AdelicGroupPoints F G
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
variable [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
local notation "Δ" => simpleRelativeRoots i ν
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter
  parabolicDynamic hG
local notation "B" => Lp ℂ 2 (rankOneBoundaryMeasure hG hi hν hK)
local notation "m" => normOneRationalQuotientHaarMeasure F G
local notation "Q" => NormOneRationalQuotient F G
local notation "P" => canonicalNormOnePullback hG
local notation "LI" => IsLocallyBoundedInvariant (AdelicGroupPoints.rationalSubgroup F G)
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- At one finite level, realize boundary pairings by eigenrows in a common representation
with the eigenvalue shift given by the square of the decay rate. -/
def HasRankOneInducedRows (α : characterLattice T) (hs : SmoothOfRelativeDimension d G.X.hom)
    (X : Fin n → smoothModel F d) (ρ : Representation ℂ A H) (U : OpenSubgroup Hf) : Prop :=
  ∃ (T₀ v : V T) (I : Type) (e : I → E) (f : I → A → ℂ) (s r : I → ℝ) (b : I → B),
    (∀ β ∈ Δ, 0 < eval T β v) ∧ Orthonormal ℂ e ∧
    fixedIn π₀ (discretePart π₀) (finiteLevel U : Set A) ⊓ (Cusp)ᗮ ≤
      (Submodule.span ℂ (Set.range e)).topologicalClosure ∧
    (∀ j, e j ∈ discreteEigenblock hs (normOneTangent hs hG ∘ X) π₀ U (s j)) ∧
    (∀ j, LI (f j)) ∧ (∀ j, (P (e j) : Q → ℂ) =ᵐ[m] normOneRationalRestriction (f j)) ∧
    (∀ j, HasRankOneBoundaryValue hG hi hν D hK α T₀ v (f j) (r j) (b j)) ∧
    ∃ (z : I → H) (d₀ : ℝ), (∀ j, r j ≤ d₀) ∧
      (∀ j, SmoothEigenrow hs (normOneTangent hs hG ∘ X) ρ (z j) ((s j + r j ^ 2 : ℝ) : ℂ)) ∧
      (∀ j, ∀ k ∈ U, ρ (ofFinite F G k) (z j) = z j) ∧
      (∀ j l, ⟪b j, b l⟫_ℂ = ⟪z j, z l⟫_ℂ)

variable {hG hi hν D hK} {α : characterLattice T} [CompleteSpace H]
  {ρ : Representation ℂ (AdelicGroupPoints F G) H}
  (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖) (hc : ∀ x, Continuous fun g => ρ g x)
  (hz : ∀ g ∈ canonicalSubgroup F G, ∀ x, ρ g x = x) (ht : HasHilbertSchmidtTests ρ)

include hρ hc hz ht in
/-- A uniform upper bound on the rates turns the auxiliary spectral count into a polynomial
bound on the span of the boundary data at bounded original eigenvalue. -/
theorem HasRankOneInducedRows.boundarySpectrum {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
    (h : HasRankOneInducedRows hG hi hν D hK α hs X ρ U) (hU : IsCompact (U : Set Hf))
    (hX : let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v;
      Submodule.span ℝ (Set.range X) = ⊤) : HasRankOneBoundarySpectrum hG hi hν D hK α hs X U := by
  obtain ⟨T₀, v, I, e, f, s, r, b, hv, ho, hd, he, hf, hp, hb, z, d₀, hr, hz', hu, hg⟩ := h
  obtain ⟨ho', C, k, hC, hbound⟩ := ht.gramBound hρ hG hc hz hU hs hX hz' hu hg
  let a := 1 + d₀ ^ 2
  have ha : 1 ≤ a := le_add_of_nonneg_right (sq_nonneg _)
  refine ⟨T₀, v, I, e, f, s, r, b, hv, ho, hd, he, hf, hp, hb,
    fun j l hne => ho' j l (fun h => hne (Complex.ofReal_injective h)),
    a, C * a ^ k, k, ha, mul_nonneg hC (pow_nonneg (zero_le_one.trans ha) _), ?_⟩
  intro R hR
  have haR := one_le_mul_of_one_le_of_one_le ha hR
  obtain ⟨W, hW, hdim, hmem⟩ := hbound (a * R) haR
  refine ⟨W, hW, by rwa [mul_pow, ← mul_assoc] at hdim, ?_⟩
  intro j hj
  rw [Complex.norm_real, Real.norm_eq_abs] at hj
  have hrj : r j ^ 2 ≤ d₀ ^ 2 := pow_le_pow_left₀ (hb j).1.le (hr j) _
  have hj' : |s j + r j ^ 2| ≤ a * R := calc
    _ ≤ |s j| + |r j ^ 2| := abs_add_le _ _
    _ ≤ R + d₀ ^ 2 := by rw [abs_of_nonneg (sq_nonneg (r j))]; exact add_le_add hj hrj
    _ ≤ a * R := by dsimp [a]; nlinarith [mul_nonneg (sq_nonneg d₀) (sub_nonneg.mpr hR)]
  refine ⟨(le_abs_self _).trans (hj'.trans (by nlinarith)), hmem j ?_⟩
  rwa [Complex.norm_real, Real.norm_eq_abs]

include hρ hc hz ht in
/-- Reduction of discrete trace class to a shifted realization of the rank-one boundary rows. -/
theorem canonicalTraceClass_of_rankOneInducedRows (hr : Δ = {α})
    (hmax : IsMaximalCompactSubgroup F G K) {Kinf : Subgroup M} {J : Finset (Fin n)}
    (hX : AdaptedFrame hs Kinf X J) (hKinf : IsCompact (Kinf : Set M))
    (h : ∀ U : OpenSubgroup Hf, IsCompact (U : Set Hf) → finiteLevel U ≤ K →
      HasRankOneInducedRows hG hi hν D hK α hs X ρ U) : CanonicalDiscreteTraceClass hG := by
  apply canonicalTraceClass_of_rankOneBoundarySpectrum (hi := hi) (hν := hν) (D := D)
    (hK := hK) hr hmax hX hKinf
  exact fun U hU hUK => (h U hU hUK).boundarySpectrum hρ hc hz ht hU hX.1

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
