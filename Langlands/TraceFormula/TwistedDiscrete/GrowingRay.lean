import Langlands.TraceFormula.TwistedDiscrete.GrowingGreenPairing
import Langlands.TraceFormula.TwistedDiscrete.ArthurProjectionRay
import Langlands.TraceFormula.TwistedDiscrete.DiscreteEigenrows
import Langlands.Analysis.MovingProfile

/-! # Counting growing modes along an Arthur projection ray -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped ComplexConjugate CategoryTheory.MonObj InnerProductSpace Topology
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.ArthurTruncation Langlands.Global.ArthurParabolicSpaces
open Langlands.Global.AdelicSiegelFactors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  {K : Subgroup (AdelicGroupPoints F G)}
local notation "A" => AdelicGroupPoints F G
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "L" => Fintype.linearCombination ℂ
variable
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
local notation "Δ" => simpleRelativeRoots i ν
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
variable {hG hi D hK} {hρ : Function.Bijective (restrictToTorus F i ν ∅)}
  {T₀ v : V T} {S : ℝ → Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))} [∀ a, CompleteSpace (S a)]
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}

/-- Equal-cutoff pairings for smoothly cut off modes, together with the
pairing of the images against those modes at the initial cutoff. -/
def HasGrowingRayPairing (S : ℝ → Submodule ℂ E) [∀ a, CompleteSpace (S a)]
    {I B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B] (e z : I → E)
    (b : I → B) (t : I → ℂ) (q : ℝ) : Prop :=
  (∀ a ∈ Set.Icc (0 : ℝ) 2, ∀ j k, ⟪rayTail S a (e j), rayTail S a (e k)⟫_ℂ =
    ∫ u in a..2, ⟪radialCutoff (t j) (b j) u, radialCutoff (t k) (b k) u⟫_ℂ) ∧
  ∀ j k, ⟪rayTail S 0 (z j), rayTail S 0 (e k)⟫_ℂ =
    ∫ u in (0 : ℝ)..2, ⟪radialImage q (radialCutoff (t j) (b j)) u, radialCutoff (t k) (b k) u⟫_ℂ

variable {I B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  {e z : I → Lp ℂ 2 (canonicalMeasure F G)} {b : I → B} {t : I → ℂ} {q : ℝ}

omit [IsAffineHom G.X.hom] in
theorem HasGrowingRayPairing.tailPairing (h : HasGrowingRayPairing S e z b t q) :
    HasRadialTailPairing (S 0) e z b t := by
  intro j k
  change ⟪rayTail S 0 (z j), rayTail S 0 (e k)⟫_ℂ - ⟪rayTail S 0 (e j), rayTail S 0 (z k)⟫_ℂ = _
  rw [← inner_conj_symm (rayTail S 0 (e j)), h.2, h.2, ← radialCutoff.green q]
  congr 1
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
    intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2), ← integral_conj]
  simp only [inner_conj_symm]

include hν in
theorem HasGrowingRayPairing.movingProfile (h : HasGrowingRayPairing S e z b t q)
    (hS : IsArthurProjectionRay hG hi D hK hρ T₀ v S) :
    HasMovingProfile (fun a j => rayTail S a (e j)) (fun j => radialCutoff (t j) (b j)) 2 := by
  refine ⟨by norm_num, fun j => (radialCutoff.smooth _ _).differentiable (by simp), ?_⟩
  intro a ha c hc j k
  exact (hS.tail_pairing hν ha.1 hc.1 _ _).trans
    (h.1 _ ⟨ha.1.trans (le_max_left _ _), max_le ha.2 hc.2⟩ j k)

include hν in
/-- The ray supplies compact equivariance and separation from small translates.
It suffices for the equation defect to lie in the initial tail space. -/
theorem HasGrowingRayPairing.truncation [Fintype I] (h : HasGrowingRayPairing S e z b t q)
    (hS : IsArthurProjectionRay hG hi D hK hρ T₀ v S)
    (hmax : IsMaximalCompactSubgroup F G K) (hle : finiteLevel U ≤ K)
    (hd : ∀ j, HasFrameSecondDerivative hG hs X (e j) (z j))
    (hz : ∀ j, z j - ((q : ℂ) - t j ^ 2) • e j ∈ (S 0)ᗮ)
    (hf : ∀ j, ∀ k ∈ U, π₀ (ofFinite F G k) (e j) = e j) :
    HasGrowingTruncation hG hs X U (S 0) (fun j => (S 0).orthogonalProjectionOnto (e j)) b t q := by
  refine h.tailPairing.growingTruncation hd (fun _ => rfl) ?_ ?_ ?_
  · intro j
    rw [← map_smul, ← sub_eq_zero, ← map_sub]
    exact Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (hz j)
  · intro j k hk
    have hmem : ofFinite F G k ∈ finiteLevel U := ⟨k, hk, rfl⟩
    change π₀ (ofFinite F G k) ((S 0).starProjection (e j)) = (S 0).starProjection (e j)
    rw [← hS.project_compact le_rfl (hle hmem), hf j k hk]
  · intro x hx l c hc
    obtain ⟨A₀, hA, horth⟩ := hS.shifted_orthogonality hν hmax hc
    have h0 (j : I) : rayTail S 0 (e j) ∈ (S 0)ᗮ := (S 0).sub_starProjection_mem_orthogonal _
    have hn := (h.movingProfile hν hS).negligibleBoundary
      (T := fun u y => π₀ (ofInfinite F G (c u)) y) h0 hA (horth.mono fun _ ht j => ht (e j)) x
      (by simpa only [radialCutoff.zero] using hx)
    simpa only [Fintype.linearCombination_apply, rayTail, smul_sub, Finset.sum_sub_distrib,
      map_sum, map_smul] using hn

include hν in
/-- A uniform rate count at each threshold from the equal-cutoff formulas. -/
theorem IsArthurProjectionRay.growingBound (hS : IsArthurProjectionRay hG hi D hK hρ T₀ v S)
    (hmax : IsMaximalCompactSubgroup F G K) (hle : finiteLevel U ≤ K)
    (hU : IsCompact (U : Set Hf)) (hs : SmoothOfRelativeDimension d G.X.hom)
    (hX : let := fun p : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F p;
      Submodule.span ℝ (Set.range X) = ⊤) :
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      ∀ (I B : Type*) [Fintype I] [NormedAddCommGroup B] [InnerProductSpace ℂ B]
        (e z : I → E) (b : I → B) (t : I → ℂ) (q : ℝ),
        HasGrowingRayPairing S e z b t q → (∀ j, HasFrameSecondDerivative hG hs X (e j) (z j)) →
        (∀ j, z j - ((q : ℂ) - t j ^ 2) • e j ∈ (S 0)ᗮ) →
        (∀ j, ∀ k ∈ U, π₀ (ofFinite F G k) (e j) = e j) → Function.Injective t →
        (∀ j, b j ≠ 0) → (∀ j, 0 < (t j).re) → (∀ j, ‖t j‖ ≤ R) → q ≤ R ^ 2 →
        (Fintype.card I : ℝ) ≤ 8 * Module.finrank ℂ (LinearMap.range (L b)) + C * R ^ m := by
  obtain ⟨C, m, hC, hbound⟩ := (hS.2.1 0 le_rfl).2.exists_growingBound hU hs hX
  refine ⟨C, m, hC, ?_⟩
  intro R hR I B _ _ _ e z b t q h hd hz hf
  exact hbound R hR I B _ b t q (h.truncation hν hS hmax hle hd hz hf)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
