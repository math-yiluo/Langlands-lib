import Langlands.Analysis.CauchyTailGram
import Langlands.TraceFormula.TwistedDiscrete.MixedFrameDerivative

/-! # Counting by a rank-one truncation and its boundary -/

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

/-- Conditions on the truncation of a family with rank-one exponential
tails. The boundary approximation is needed only after cancellation of the
boundary values. -/
def HasRankOneTruncation (hs : SmoothOfRelativeDimension d G.X.hom)
    (X : Fin n → smoothModel F d) (U : OpenSubgroup Hf) (S : Submodule ℂ E) [CompleteSpace S]
    {I B : Type*} [Fintype I] [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (e : I → E) (b : I → B) (s r : I → ℝ) : Prop :=
  HasCauchyTail (fun i => e i - S.starProjection (e i)) b r ∧
  (∀ i j, s i + r i ^ 2 ≠ s j + r j ^ 2 → ⟪b i, b j⟫_ℂ = 0) ∧
  (∀ i, ∀ k ∈ U, π₀ (ofFinite F G k) (S.starProjection (e i)) = S.starProjection (e i)) ∧
  ∀ a : I → ℂ, L b a = 0 → ∀ j (c : ℝ → M), DirectionalFlow hs (X j) c →
    HasNegligibleBoundary S (fun t y => π₀ (ofInfinite F G (c t)) y)
      (L e a - S.starProjection (L e a))

variable {hG} {S : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))} [CompleteSpace S]
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
  {I B : Type*} [Fintype I] [NormedAddCommGroup B] [InnerProductSpace ℂ B]
  {e : I → Lp ℂ 2 (canonicalMeasure F G)} {b : I → B} {s r : I → ℝ}

/-- At the cost of the boundary rank the family gives a subspace of the
truncation range with uniformly controlled displacement. -/
theorem HasRankOneTruncation.exists_subspace (h : HasRankOneTruncation hG hs X U S e b s r)
    (he : Orthonormal ℂ e)
    (hspec : ∀ i, SmoothEigenrow hs (normOneTangent hs hG ∘ X) π₀ (e i) (s i))
    {R : ℝ} (hR : 0 < R) (hr : ∀ i, s i + r i ^ 2 ≤ R ^ 2) :
    ∃ V : Submodule ℂ S, FiniteDimensional ℂ V ∧
      Module.finrank ℂ (LinearMap.range (L b)) + Module.finrank ℂ V = Fintype.card I ∧
      (∀ y ∈ V, ∀ k ∈ U, π₀ (ofFinite F G k) (y : E) = y) ∧
      (∀ y ∈ V, FrameDisplacement hG hs X (3 * R) (y : E)) := by
  let p (i : I) := S.orthogonalProjectionOnto (e i)
  let w (i : I) := e i - S.starProjection (e i)
  have hsplit (i j : I) : ⟪e i, e j⟫_ℂ = ⟪p i, p j⟫_ℂ + ⟪w i, w j⟫_ℂ := by
    have hw : ⟪w i, S.starProjection (e j)⟫_ℂ = 0 :=
      (S.mem_orthogonal' _).mp (S.sub_starProjection_mem_orthogonal _) _
        (S.starProjection_apply_mem _)
    rw [show w j = e j - S.starProjection (e j) from rfl, inner_sub_right, hw, sub_zero]
    rw [show w i = e i - S.starProjection (e i) from rfl, inner_sub_left]
    have hp : ⟪p i, p j⟫_ℂ = ⟪S.starProjection (e i), e j⟫_ℂ :=
      S.inner_orthogonalProjectionOnto_eq_of_mem_left (p i) (e j)
    rw [hp, add_sub_cancel]
  obtain ⟨V, hV, hdim, hrep⟩ := h.1.exists_subspace he hsplit h.2.1 hr
  have hproj (a : I → ℂ) : S.orthogonalProjectionOnto (L e a) = L p a := by
    simp only [Fintype.linearCombination_apply, map_sum, map_smul, p]
  refine ⟨V, hV, hdim, ?_, ?_⟩
  · intro y hy k hk
    obtain ⟨a, -, rfl, -⟩ := hrep y hy
    rw [← hproj]
    change π₀ (ofFinite F G k) (S.starProjection (L e a)) = S.starProjection (L e a)
    simp only [Fintype.linearCombination_apply, map_sum, map_smul, fun i => h.2.2.1 i k hk]
  · intro y hy
    obtain ⟨a, ha, hya, hbound⟩ := hrep y hy
    have hm := HasFrameSecondDerivative.linearCombination
      (fun i => (hspec i).frameSecondDerivative) a
    apply hm.frameDisplacement y.property _ hR
    · have hz : L (fun i => (s i : ℂ) • e i) a = L e (fun i => s i * a i) := by
        simp only [Fintype.linearCombination_apply, smul_smul, mul_comm]
      rw [hz]
      rw [← hproj, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at hbound
      exact (inner_re_symm (𝕜 := ℂ) _ _).trans_le hbound
    · have hy' : S.starProjection (L e a) = (y : E) := congrArg Subtype.val ((hproj a).trans hya)
      rw [← hy']
      exact h.2.2.2 a ha

/-- A polynomial bound for the family size with an additive boundary rank.
The constants are independent of the family, rates, and boundary space. -/
theorem HasTraceClassCompressions.exists_rankOneBound (ht : HasTraceClassCompressions hG S)
    (hU : IsCompact (U : Set Hf)) (hs : SmoothOfRelativeDimension d G.X.hom)
    (hX : let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v;
      Submodule.span ℝ (Set.range X) = ⊤) :
    ∃ (C : ℝ) (m : ℕ), 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      ∀ (I B : Type*) [Fintype I] [NormedAddCommGroup B] [InnerProductSpace ℂ B]
        (e : I → E) (b : I → B) (s r : I → ℝ), Orthonormal ℂ e →
        (∀ i, SmoothEigenrow hs (normOneTangent hs hG ∘ X) π₀ (e i) (s i)) →
        HasRankOneTruncation hG hs X U S e b s r → (∀ i, s i + r i ^ 2 ≤ R ^ 2) →
        (Fintype.card I : ℝ) ≤ Module.finrank ℂ (LinearMap.range (L b)) + C * R ^ m := by
  obtain ⟨C, m, hC, hbound⟩ := ht.exists_finrankBound hU hs hX
  refine ⟨C * 3 ^ m, m, by positivity, ?_⟩
  intro R hR I B _ _ _ e b s r he hspec h hr
  obtain ⟨V, hV, hdim, hfix, hmove⟩ := h.exists_subspace he hspec (by linarith : 0 < R) hr
  have hsize := hbound (3 * R) (by linarith) V hfix hmove
  rw [mul_pow, ← mul_assoc] at hsize
  rw [← hdim, Nat.cast_add]
  exact add_le_add le_rfl hsize

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
