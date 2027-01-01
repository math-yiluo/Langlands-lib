import Langlands.Analysis.RankOneGreenIdentity
import Langlands.TraceFormula.TwistedDiscrete.MixedFrameDerivative

/-! # Counting growing rank-one modes at a fixed threshold -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  (hG : IsConnectedReductive G)
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "L" => Fintype.linearCombination ℂ

/-- A finite family at one real threshold. The extensions and their weak
frame Laplacians are in the ambient Hilbert space. Only their projections are
prescribed by the spectral parameters. -/
def HasGrowingTruncation (hs : SmoothOfRelativeDimension d G.X.hom)
    (X : Fin n → smoothModel F d) (U : OpenSubgroup Hf) (S : Submodule ℂ E) [CompleteSpace S]
    {I B : Type*} [Fintype I] [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (v : I → S) (b : I → B) (t : I → ℂ) (q : ℝ) : Prop :=
  HasRankOneGreenIdentity v b t ∧
  (∀ i, ∀ k ∈ U, π₀ (ofFinite F G k) (v i : E) = v i) ∧
  ∃ e z : I → E, (∀ i, HasFrameSecondDerivative hG hs X (e i) (z i)) ∧
    (∀ i, S.orthogonalProjectionOnto (e i) = v i) ∧
    (∀ i, S.orthogonalProjectionOnto (z i) = ((q : ℂ) - t i ^ 2) • v i) ∧
    ∀ x : I → ℂ, L b x = 0 → ∀ j (c : ℝ → M), DirectionalFlow hs (X j) c →
      HasNegligibleBoundary S (fun r y => π₀ (ofInfinite F G (c r)) y)
        (L e x - S.starProjection (L e x))

variable {hG} {S : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))} [CompleteSpace S]
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
  {I B : Type*} [Fintype I] [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  {v : I → S} {b : I → B} {t : I → ℂ} {q R : ℝ}

private theorem radius_bound (hR : 1 ≤ R) (hq : q ≤ R ^ 2) :
    q + (1 + R) ^ 4 ≤ (5 * R ^ 2) ^ 2 := by
  have h1 : (1 + R) ^ 4 ≤ (2 * R) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) _
  have h2 : R ^ 2 ≤ R ^ 4 := pow_le_pow_right₀ hR (by decide)
  nlinarith [show 0 ≤ R ^ 4 from by positivity]

/-- The boundary-free subspace supplied by the Green identity satisfies
a common displacement bound along every flow of the frame. -/
theorem HasGrowingTruncation.exists_subspace (h : HasGrowingTruncation hG hs X U S v b t q)
    (hi : Function.Injective t) (hb : ∀ i, b i ≠ 0) (hp : ∀ i, 0 < (t i).re)
    (hR : 1 ≤ R) (ht : ∀ i, ‖t i‖ ≤ R) (hq : q ≤ R ^ 2) :
    ∃ V : Submodule ℂ S, FiniteDimensional ℂ V ∧
      Fintype.card I ≤ 8 * (Module.finrank ℂ (LinearMap.range (L b)) + Module.finrank ℂ V) ∧
      (∀ y ∈ V, ∀ k ∈ U, π₀ (ofFinite F G k) (y : E) = y) ∧
      (∀ y ∈ V, FrameDisplacement hG hs X (15 * R ^ 2) (y : E)) := by
  obtain ⟨hg, hfix, e, z, hz, he, hproj, hn⟩ := h
  have hR' : 0 < R := by linarith
  obtain ⟨V, hV, hdim, hrep⟩ := hg.exists_subspace hi hb hp hR' ht q
  have hev (x : I → ℂ) : S.orthogonalProjectionOnto (L e x) = L v x := by
    simp only [Fintype.linearCombination_apply, map_sum, map_smul, he]
  have hzv (x : I → ℂ) : S.orthogonalProjectionOnto (L z x) =
      L v (fun i => (q - t i ^ 2) * x i) := by
    simp only [Fintype.linearCombination_apply, map_sum, map_smul, hproj, smul_smul, mul_comm]
  refine ⟨V, hV, hdim, ?_, ?_⟩
  · intro y hy k hk
    obtain ⟨x, _, rfl, _⟩ := hrep y hy
    change π₀ (ofFinite F G k) (S.subtype (L v x)) = S.subtype (L v x)
    simp only [Fintype.linearCombination_apply, map_sum, map_smul, Submodule.subtype_apply,
      fun i => hfix i k hk]
  · intro y hy
    obtain ⟨x, hx, hxy, hle⟩ := hrep y hy
    have hdiff := HasFrameSecondDerivative.linearCombination hz x
    rw [show 15 * R ^ 2 = 3 * (5 * R ^ 2) by ring]
    apply hdiff.frameDisplacement y.property _ (by positivity)
    · rw [← hzv, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at hle
      exact (inner_re_symm (𝕜 := ℂ) _ _).trans_le (hle.trans
        (mul_le_mul_of_nonneg_right (radius_bound hR hq) (sq_nonneg _)))
    · have heq : S.starProjection (L e x) = (y : E) := congrArg Subtype.val ((hev x).trans hxy)
      rw [← heq]
      exact hn x hx

/-- At a fixed threshold, trace-class compression bounds the number of
distinct growing rates by a polynomial plus eight times the boundary rank. -/
theorem HasTraceClassCompressions.exists_growingBound (hc : HasTraceClassCompressions hG S)
    (hU : IsCompact (U : Set Hf)) (hs : SmoothOfRelativeDimension d G.X.hom)
    (hX : let := fun p : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F p;
      Submodule.span ℝ (Set.range X) = ⊤) :
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      ∀ (I B : Type*) [Fintype I] [NormedAddCommGroup B] [InnerProductSpace ℂ B]
        (v : I → S) (b : I → B) (t : I → ℂ) (q : ℝ),
        HasGrowingTruncation hG hs X U S v b t q → Function.Injective t → (∀ i, b i ≠ 0) →
        (∀ i, 0 < (t i).re) → (∀ i, ‖t i‖ ≤ R) → q ≤ R ^ 2 →
        (Fintype.card I : ℝ) ≤ 8 * Module.finrank ℂ (LinearMap.range (L b)) + C * R ^ m := by
  obtain ⟨C, m, hC, hbound⟩ := hc.exists_finrankBound hU hs hX
  refine ⟨8 * C * 15 ^ m, 2 * m, by positivity, ?_⟩
  intro R hR I B _ _ _ v b t q h hi hb hp ht hq
  obtain ⟨V, hV, hdim, hfix, hmove⟩ := h.exists_subspace hi hb hp hR ht hq
  have hsize := hbound (15 * R ^ 2) (by nlinarith) V hfix hmove
  have hd : (Fintype.card I : ℝ) ≤ 8 * ((Module.finrank ℂ (LinearMap.range (L b)) : ℝ) +
      Module.finrank ℂ V) := by exact_mod_cast hdim
  refine hd.trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ((mul_le_mul_of_nonneg_left hsize (by norm_num : (0 : ℝ) ≤ 8)).trans_eq ?_)
  rw [mul_pow, pow_mul]
  ring

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
