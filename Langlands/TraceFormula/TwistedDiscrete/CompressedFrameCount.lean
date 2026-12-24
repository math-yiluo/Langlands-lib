import Langlands.TraceFormula.TwistedDiscrete.DiscreteTraceEstimate
import Langlands.TraceFormula.TwistedDiscrete.AdelicTraceCount

/-! # Counting by compressed tests on the canonical quotient -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Set Metric
open scoped CategoryTheory.MonObj CompactlySupported Manifold ContDiff ENNReal NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicGardingApproximation
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace
open Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  (hG : IsConnectedReductive G)
local notation "H" => AdelicGroupPoints F G
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "μ" => canonicalMeasure F G
local notation "dg" => (Measure.haar : Measure H)
local notation "E" => Lp ℂ 2 μ
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "dm" => (Measure.haar : Measure M)
local notation "I∞" => 𝓘(ℝ, smoothModel F d)

/-- Trace class after compressing ordinary convolutions to a closed subspace,
without assuming invariance of the subspace under translations. -/
def HasTraceClassCompressions (S : Submodule ℂ E) [CompleteSpace S] : Prop :=
  ∀ f : CompactTest F G, IsTraceClass (testCompression (ρ := π₀)
    (norm_canonicalL2RightAction hG)
    (fun x => (continuous_canonicalL2RightAction_orbit hG x).aestronglyMeasurable) S f)

/-- Linear displacement along the directions of a spanning frame. -/
def FrameDisplacement (hs : SmoothOfRelativeDimension d G.X.hom) (X : Fin n → smoothModel F d)
    (R : ℝ) (y : E) : Prop :=
  ∀ i (c : ℝ → M), DirectionalFlow hs (X i) c → ∀ t,
    ‖π₀ (ofInfinite F G (c t)) y - y‖ ≤ R * |t| * ‖y‖

variable {hG} {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
    {S : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))} [CompleteSpace S]

theorem FrameDisplacement.box {R : ℝ} {y : E} (h : FrameDisplacement hG hs X R y)
    (hy : ‖y‖ = 1) (hR : 0 ≤ R) {c : Fin n → ℝ → M} (hc : ∀ i, DirectionalFlow hs (X i) (c i))
    {r : ℝ} {a : M} (ha : a ∈ frameBox c r) :
    ‖π₀ (ofInfinite F G a) y - y‖ ≤ n * (R * r) := by
  obtain ⟨t, ht, rfl⟩ := ha
  rw [mem_closedBall, dist_zero_right] at ht
  have hb (i : Fin n) : ‖π₀ (ofInfinite F G (c i (t i))) y - y‖ ≤ R * r := by
    have hi := h i _ (hc i) (t i)
    rw [hy, mul_one] at hi
    exact hi.trans (mul_le_mul_of_nonneg_left ((norm_le_pi_norm t i).trans ht) hR)
  suffices ∀ l : List (Fin n), ‖π₀ (ofInfinite F G (l.map fun i => c i (t i)).prod) y - y‖ ≤
      (l.length : ℝ) * (R * r) by
    simpa only [frameProduct, List.length_finRange] using this (List.finRange n)
  intro l
  induction l with
  | nil => simp only [List.map_nil, List.prod_nil, List.length_nil, Nat.cast_zero, map_one,
      Module.End.one_apply, sub_self, norm_zero, zero_mul, le_refl]
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm]
    exact (norm_move_mul_le (norm_canonicalL2RightAction hG) y _ _).trans (add_le_add (hb i) ih)

private theorem positive_moved_pairing {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {y z : V} (hy : ‖y‖ = 1) (h : ‖z - y‖ ≤ 1 / 2) : 1 / 2 ≤ (⟪y, z⟫_ℂ).re := by
  have hb := (Complex.re_le_norm _).trans (norm_inner_le_norm y (y - z))
  rw [inner_sub_right, Complex.sub_re, inner_self_eq_norm_sq_to_K, hy,
    RCLike.ofReal_one, one_pow, Complex.one_re, one_mul, norm_sub_rev] at hb
  linarith

/-- A common polynomial dimension bound for all finite-dimensional subspaces with
fixed finite level and bounded displacement. The subspaces can vary with the bound. -/
theorem HasTraceClassCompressions.exists_finrankBound (ht : HasTraceClassCompressions hG S)
    (hU : IsCompact (U : Set Hf)) (hs : SmoothOfRelativeDimension d G.X.hom)
    (hX : let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v;
      Submodule.span ℝ (Set.range X) = ⊤) :
    ∃ (C : ℝ) (b : ℕ), 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ W : Submodule ℂ S, ∀ [FiniteDimensional ℂ W],
      (∀ y ∈ W, ∀ k ∈ U, π₀ (ofFinite F G k) (y : E) = y) →
      (∀ y ∈ W, FrameDisplacement hG hs X R (y : E)) →
      (Module.finrank ℂ W : ℝ) ≤ C * R ^ b := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  choose c hc using fun i => exists_directionalFlow hs (X i)
  have hsc : ∀ i, ContMDiff 𝓘(ℝ) I∞ ∞ (c i) := fun i => (hc i).1
  obtain ⟨ε, hε, hεn, hb⟩ := exists_smoothFrameTests dm hsc (fun i => (hc i).2.1) X
    (fun i => (hc i).2.2.2) hX (show 0 < 1 / (2 * ((n : ℝ) + 1)) by positivity)
  let P (y : S) := ∀ k ∈ U, π₀ (ofFinite F G k) (y : E) = y
  let Low (R : ℝ) (y : S) := FrameDisplacement hG hs X R (y : E)
  let D (y : S) (a : M) := ⟪(y : E), π₀ (ofInfinite F G a) (y : E)⟫_ℂ
  have hcπ (y : S) : Continuous fun a : M => π₀ (ofInfinite F G a) (y : E) :=
    (continuous_canonicalL2RightAction_orbit hG (y : E)).comp (ofInfinite F G).continuous
  have hD (y : S) : Continuous (D y) := continuous_const.inner (hcπ y)
  have htr (f : ManifoldTestFunction I∞ M) : ∃ T : S →L[ℂ] S, IsTraceClass T ∧
      ∀ y, P y → ⟪y, T y⟫_ℂ = ∫ a, (f : M → ℂ) a * D y a ∂dm := by
    have hf := liftArchimedeanKernel_isTestFunction hs U.toSubgroup U.isOpen hU
      (f : M → ℂ) f.hasCompactSupport f.contMDiff
    refine ⟨_, ht ⟨_, hf⟩, fun y hy => ?_⟩
    have hl := integral_liftArchimedeanKernel (canonicalL2BoundedRightAction hG) U.toSubgroup
      U.isOpen hU (f : M → ℂ) f.contMDiff.continuous f.hasCompactSupport (y : E)
      (continuous_canonicalL2RightAction_orbit hG _) hy
    have hi : Integrable (fun a => (f : M → ℂ) a • π₀ (ofInfinite F G a) (y : E)) dm :=
      (f.contMDiff.continuous.smul (hcπ y)).integrable_of_hasCompactSupport
        f.hasCompactSupport.smul_right
    simp only [testCompression, ContinuousLinearMap.comp_apply,
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, Submodule.subtypeL_apply,
      integratedOperator_apply]
    refine (congrArg (fun z : E => ⟪(y : E), z⟫_ℂ) hl).trans ?_
    refine (integral_inner (𝕜 := ℂ) hi (y : E)).symm.trans (integral_congr_ae ?_)
    exact Eventually.of_forall fun a => inner_smul_right _ _ _
  have hpos (R : ℝ) (hR : 1 ≤ R) (y : S) (_ : P y) (hl : Low R y) (hy : ‖y‖ = 1)
      (a : M) (ha : a ∈ frameBox c (ε * R⁻¹)) : 1 / 2 ≤ (D y a).re := by
    have hp := zero_lt_one.trans_le hR
    apply positive_moved_pairing (y := (y : E)) (z := π₀ (ofInfinite F G a) (y : E)) hy
    refine (FrameDisplacement.box hl hy hp.le hc ha).trans ?_
    rw [mul_left_comm R, mul_inv_cancel₀ hp.ne', mul_one]
    have h := (le_div_iff₀ (by positivity)).mp hεn
    linarith
  obtain ⟨C, b, hC, hcount⟩ := hb.polynomialBound P Low D hD htr hpos
  refine ⟨C, b, hC, ?_⟩
  intro R hR W _ hw hd
  let e := stdOrthonormalBasis ℂ W
  have he : Orthonormal ℂ (fun i => (e i : S)) := ⟨e.orthonormal.1, e.orthonormal.2⟩
  simpa only [Fintype.card_fin] using hcount R hR _ _ he
    (fun i => hw _ (e i).property) (fun i => hd _ (e i).property)

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
