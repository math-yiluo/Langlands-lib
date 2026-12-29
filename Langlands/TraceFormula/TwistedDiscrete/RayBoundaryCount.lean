import Langlands.Analysis.MovingThresholdExpansion
import Langlands.TraceFormula.TwistedDiscrete.ThresholdTruncationCount
import Langlands.TraceFormula.TwistedDiscrete.ArthurProjectionRay
import Langlands.TraceFormula.TwistedDiscrete.DiscreteEigenrows

/-! # Counting eigenrows from one-sided pairings on an Arthur projection ray -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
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
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  {K : Subgroup (AdelicGroupPoints F G)}
local notation "A" => AdelicGroupPoints F G
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "L" => Fintype.linearCombination ℂ

/-- Pair a single tail with an untruncated row. Speeds may differ across faces.
The budget concerns the joint initial boundary map on the selected rows. -/
def HasRayBoundaryData (S : ℝ → Submodule ℂ E) [∀ a, CompleteSpace (S a)]
    {I : Type} [Fintype I] (e : I → E) (s : I → ℝ) (budget : ℝ) : Prop :=
  ∃ (J B : Type) (_ : Fintype J) (_ : NormedAddCommGroup B) (_ : InnerProductSpace ℂ B)
    (b : J → I → B) (q v : J → ℝ) (d : J → I → ℝ),
    (∀ j, 0 ≤ v j) ∧ (∀ j i, 0 < d j i) ∧ (∀ j i, b j i ≠ 0 → s i + d j i ^ 2 = q j) ∧
    (∀ j l, j ≠ l → ∀ i k, ⟪b j i, b l k⟫_ℂ = 0) ∧
    (∀ a : ℝ, 0 ≤ a → ∀ i k, ⟪e i, rayTail S a (e k)⟫_ℂ =
      ∑ j, ∫ t in Set.Ioi (v j * a), Real.exp (-(d j i + d j k) * t) • ⟪b j i, b j k⟫_ℂ) ∧
    (Module.finrank ℂ (LinearMap.range (L (fun i => ∑ j, b j i))) : ℝ) ≤ budget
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

include hν in
/-- The boundary budget bounds the dimension lost on compression. The compressed
vectors retain their finite level and satisfy a common displacement bound. -/
theorem IsArthurProjectionRay.boundary_subspace (hS : IsArthurProjectionRay hG hi D hK hρ T₀ v S)
    (hmax : IsMaximalCompactSubgroup F G K) (hle : finiteLevel U ≤ K)
    {I : Type} [Fintype I] {e : I → E} {s : I → ℝ} {budget : ℝ}
    (h : HasRayBoundaryData S e s budget) (he : Orthonormal ℂ e)
    (hrow : ∀ j, e j ∈ discreteEigenblock hs (normOneTangent hs hG ∘ X) π₀ U (s j))
    {R : ℝ} (hR : 0 < R) (hr : ∀ j, s j < R ^ 2) :
    ∃ W : Submodule ℂ (S 0), FiniteDimensional ℂ W ∧
      (Fintype.card I : ℝ) ≤ budget + Module.finrank ℂ W ∧
      (∀ y ∈ W, ∀ k ∈ U, π₀ (ofFinite F G k) (y : E) = y) ∧
      (∀ y ∈ W, FrameDisplacement hG hs X (3 * R) (y : E)) := by
  obtain ⟨J, B, _, _, _, b, q, u, r, hu, hr₀, hq, ho, hp, hdim⟩ := h
  let w (a : ℝ) (i : I) := rayTail S a (e i)
  let p (i : I) := (S 0).orthogonalProjectionOnto (e i)
  have hpair (a : ℝ) (i k : I) : ⟪w a i, w a k⟫_ℂ = ⟪e i, w a k⟫_ℂ := by
    unfold w rayTail
    rw [inner_sub_left, Submodule.inner_right_of_mem_orthogonal
      ((S a).starProjection_apply_mem _) (Submodule.sub_starProjection_mem_orthogonal _), sub_zero]
  have hexp : HasMovingThresholdExpansion w b s q u r := by
    refine ⟨hu, hr₀, hq, ho, fun a ha c hc i k => ?_⟩
    exact (hS.tail_pairing hν ha hc _ _).trans ((hpair _ i k).trans (hp _ (ha.trans (le_max_left _ _)) i k))
  have hsplit (i k : I) : ⟪e i, e k⟫_ℂ = ⟪p i, p k⟫_ℂ + ⟪w 0 i, w 0 k⟫_ℂ := by
    rw [hpair, show w 0 k = e k - (S 0).starProjection (e k) from rfl, inner_sub_right]
    have hpk : ⟪p i, p k⟫_ℂ = ⟪e i, (S 0).starProjection (e k)⟫_ℂ :=
      (S 0).inner_orthogonalProjectionOnto_eq_of_mem_right (p k) (e i)
    rw [hpk, add_sub_cancel]
  choose z hz using fun j => exists_exponentialTails (b := b j) (hr₀ j)
  obtain ⟨W, hW, hcard, hrep⟩ := (hexp.gram hsplit hz).exists_subspace he hr
  have hproj (a : I → ℂ) : (S 0).orthogonalProjectionOnto (L e a) = L p a := by
    simp only [Fintype.linearCombination_apply, map_sum, map_smul, p]
  refine ⟨W, hW, ?_, ?_, ?_⟩
  · rw [← hcard, Nat.cast_add]
    exact add_le_add hdim le_rfl
  · intro y hy k hk
    obtain ⟨a, -, rfl, -⟩ := hrep y hy
    rw [← hproj]
    have hmem : ofFinite F G k ∈ finiteLevel U := ⟨k, hk, rfl⟩
    change π₀ (ofFinite F G k) ((S 0).starProjection (L e a)) = (S 0).starProjection (L e a)
    rw [← hS.project_compact le_rfl (hle hmem)]
    simp only [Fintype.linearCombination_apply, map_sum, map_smul, fun i => (hrow i).1.2 _ hmem]
  · intro y hy
    obtain ⟨a, ha, hya, hbound⟩ := hrep y hy
    have hm := HasFrameSecondDerivative.linearCombination
      (fun i => (hrow i).2.frameSecondDerivative) a
    apply hm.frameDisplacement y.property _ hR
    · have hz : L (fun i => (s i : ℂ) • e i) a = L e (fun i => s i * a i) := by
        simp only [Fintype.linearCombination_apply, smul_smul, mul_comm]
      rw [hz]
      rw [← hproj, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at hbound
      exact (inner_re_symm (𝕜 := ℂ) _ _).trans_le hbound
    · have hy' : (S 0).starProjection (L e a) = (y : E) := congrArg Subtype.val ((hproj a).trans hya)
      rw [← hy']
      intro j c hc
      obtain ⟨A₀, hA, horth⟩ := hS.shifted_orthogonality hν hmax hc
      have h0 (i : I) : w 0 i ∈ (S 0)ᗮ := (S 0).sub_starProjection_mem_orthogonal _
      have hn := hexp.negligibleBoundary (T := fun t v => π₀ (ofInfinite F G (c t)) v)
        h0 hA (horth.mono fun _ ht i => ht (e i)) a ha
      simpa only [Fintype.linearCombination_apply, w, rayTail, smul_sub, Finset.sum_sub_distrib,
        map_sum, map_smul] using hn

include hν in
/-- A spanning family with polynomial boundary budgets on finite low selections
gives polynomial counting on the entire covered sector. -/
theorem IsArthurProjectionRay.eigenrowBound (hS : IsArthurProjectionRay hG hi D hK hρ T₀ v S)
    (hmax : IsMaximalCompactSubgroup F G K) (hle : finiteLevel U ≤ K)
    (hU : IsCompact (U : Set Hf)) (hs : SmoothOfRelativeDimension d G.X.hom)
    (hX : let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v;
      Submodule.span ℝ (Set.range X) = ⊤)
    {W : Submodule ℂ E} {I : Type} {e : I → E} {s : I → ℝ} (he : Orthonormal ℂ e)
    (hcover : fixedIn π₀ (discretePart π₀) (finiteLevel U : Set A) ⊓ W ≤
      (Submodule.span ℂ (Set.range e)).topologicalClosure)
    (hrow : ∀ j, e j ∈ discreteEigenblock hs (normOneTangent hs hG ∘ X) π₀ U (s j))
    {C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (htr : ∀ R : ℝ, 1 ≤ R → ∀ (N : Type) [Fintype N] (u : N ↪ I),
      (∀ j, ‖(s (u j) : ℂ)‖ ≤ R) → HasRayBoundaryData S (e ∘ u) (s ∘ u) (C * R ^ m)) :
    ∃ (D : ℝ) (n : ℕ), EigenrowBoundOn hs (normOneTangent hs hG ∘ X) π₀ U W D n := by
  obtain ⟨K₀, k, hK₀, hbound⟩ := (hS.2.1 0 le_rfl).2.exists_finrankBound hU hs hX
  refine ⟨C + K₀ * 6 ^ k, max m k, eigenrowBoundOn_of_spanning hcover (s := s) (fun j => (hrow j).2) ?_⟩
  intro R hR N _ u hu
  have hr (j : N) : (s ∘ u) j < (2 * R) ^ 2 := by
    have hj := hu j
    rw [Complex.norm_real, Real.norm_eq_abs] at hj
    exact (le_trans (le_abs_self _) hj).trans_lt (by nlinarith)
  obtain ⟨V, hV, hdim, hfix, hmove⟩ := hS.boundary_subspace hν hmax hle (htr R hR N u hu)
    (he.comp u u.injective) (fun j => hrow _) (by linarith : 0 < 2 * R) hr
  have hsize := hbound (3 * (2 * R)) (by linarith) V hfix hmove
  rw [show 3 * (2 * R) = 6 * R by ring, mul_pow, ← mul_assoc] at hsize
  rw [add_mul]
  exact hdim.trans (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (le_max_left _ _)) hC)
    (hsize.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (le_max_right _ _)) (by positivity))))

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
