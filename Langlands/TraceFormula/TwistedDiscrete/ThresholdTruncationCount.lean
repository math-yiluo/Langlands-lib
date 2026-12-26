import Langlands.Analysis.ThresholdExpansion
import Langlands.TraceFormula.TwistedDiscrete.RankOneTruncationCount
import Langlands.TraceFormula.TwistedDiscrete.ResidualTraceClass

/-! # Counting residual eigenrows with several boundary thresholds -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj InnerProductSpace Topology
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.Global.PositiveRealTorus
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  (hG : IsConnectedReductive G)
local notation "H" => AdelicGroupPoints F G
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "E" => Lp ℂ 2 (canonicalMeasure F G)
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter
  parabolicDynamic hG
local notation "L" => Fintype.linearCombination ℂ

/-- Data needed for a finite collection of low eigenrows at a fixed truncation.
The number of thresholds may depend on the collection. Only the rank of the
combined boundary map is compared with the prescribed budget `D`. -/
def HasThresholdTruncation (hs : SmoothOfRelativeDimension d G.X.hom) (X : Fin n → smoothModel F d)
    (U : OpenSubgroup Hf) (S : Submodule ℂ E) [CompleteSpace S]
    {I : Type} [Fintype I] (e : I → E) (s : I → ℝ) (D : ℝ) : Prop :=
  (∀ i, ∀ k ∈ U, π₀ (ofFinite F G k) (S.starProjection (e i)) = S.starProjection (e i)) ∧
  ∃ (J B : Type) (_ : Fintype J) (_ : NormedAddCommGroup B) (_ : InnerProductSpace ℂ B)
    (w : ℝ → I → E) (b : J → I → B) (q : J → ℝ) (d : J → I → ℝ),
    (∀ i, w 0 i = e i - S.starProjection (e i)) ∧ HasThresholdExpansion w b s q d ∧
    (Module.finrank ℂ (LinearMap.range (L (fun i => ∑ j, b j i))) : ℝ) ≤ D ∧
    ∀ j (c : ℝ → M), DirectionalFlow hs (X j) c → ∃ A : ℝ, 0 ≤ A ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, w (A * |t|) i ∈ Sᗮ ∧
        ∀ y ∈ S, ⟪w (A * |t|) i, π₀ (ofInfinite F G (c t)) y⟫_ℂ = 0

variable {hG} {S : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))} [CompleteSpace S]
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}

/-- A compression of dimension at least the family size less the boundary rank
has controlled displacement for each direction of the frame. -/
theorem HasThresholdTruncation.exists_subspace {I : Type} [Fintype I] {e : I → E}
    {s : I → ℝ} {D : ℝ} (h : HasThresholdTruncation hG hs X U S e s D)
    (he : Orthonormal ℂ e)
    (hspec : ∀ i, SmoothEigenrow hs (normOneTangent hs hG ∘ X) π₀ (e i) (s i))
    {R : ℝ} (hR : 0 < R) (hr : ∀ i, s i < R ^ 2) :
    ∃ V : Submodule ℂ S, FiniteDimensional ℂ V ∧
      (Fintype.card I : ℝ) ≤ D + Module.finrank ℂ V ∧
      (∀ y ∈ V, ∀ k ∈ U, π₀ (ofFinite F G k) (y : E) = y) ∧
      (∀ y ∈ V, FrameDisplacement hG hs X (3 * R) (y : E)) := by
  obtain ⟨hfix, J, B, _, _, _, w, b, q, d, hw, hexp, hdim, hshift⟩ := h
  let p (i : I) := S.orthogonalProjectionOnto (e i)
  have hsplit (i j : I) : ⟪e i, e j⟫_ℂ = ⟪p i, p j⟫_ℂ + ⟪w 0 i, w 0 j⟫_ℂ := by
    rw [hw, hw]
    let w (i : I) := e i - S.starProjection (e i)
    change ⟪e i, e j⟫_ℂ = ⟪p i, p j⟫_ℂ + ⟪w i, w j⟫_ℂ
    have hw : ⟪w i, S.starProjection (e j)⟫_ℂ = 0 :=
      (S.mem_orthogonal' _).mp (S.sub_starProjection_mem_orthogonal _) _
        (S.starProjection_apply_mem _)
    rw [show w j = e j - S.starProjection (e j) from rfl, inner_sub_right, hw, sub_zero]
    rw [show w i = e i - S.starProjection (e i) from rfl, inner_sub_left]
    have hp : ⟪p i, p j⟫_ℂ = ⟪S.starProjection (e i), e j⟫_ℂ :=
      S.inner_orthogonalProjectionOnto_eq_of_mem_left (p i) (e j)
    rw [hp, add_sub_cancel]
  obtain ⟨z, hz⟩ := hexp.gram hsplit
  obtain ⟨V, hV, hcard, hrep⟩ := hz.exists_subspace he hr
  have hproj (a : I → ℂ) : S.orthogonalProjectionOnto (L e a) = L p a := by
    simp only [Fintype.linearCombination_apply, map_sum, map_smul, p]
  refine ⟨V, hV, ?_, ?_, ?_⟩
  · rw [← hcard, Nat.cast_add]; exact add_le_add hdim le_rfl
  · intro y hy k hk
    obtain ⟨a, -, rfl, -⟩ := hrep y hy
    rw [← hproj]
    change π₀ (ofFinite F G k) (S.starProjection (L e a)) = S.starProjection (L e a)
    simp only [Fintype.linearCombination_apply, map_sum, map_smul, fun i => hfix i k hk]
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
      intro j c hc
      obtain ⟨A, hA, horth⟩ := hshift j c hc
      have h0 (i : I) : w 0 i ∈ Sᗮ := by rw [hw]; exact S.sub_starProjection_mem_orthogonal _
      have hn := hexp.negligibleBoundary (T := fun t v => π₀ (ofInfinite F G (c t)) v)
        h0 hA horth a ha
      simpa only [Fintype.linearCombination_apply, hw, smul_sub, Finset.sum_sub_distrib,
        map_sum, map_smul] using hn

/-- A bound on every finite selection of low rows in a spanning family is
enough to control all orthonormal families of low residual eigenrows. -/
theorem eigenrowBoundOn_of_spanning {I : Type} {e : I → E} {s : I → ℝ} {C : ℝ} {m : ℕ}
    {W : Submodule ℂ E}
    (hcover : fixedIn π₀ (discretePart π₀) (finiteLevel U : Set H) ⊓ W ≤
        (Submodule.span ℂ (Set.range e)).topologicalClosure)
    (hspec : ∀ i, SmoothEigenrow hs X π₀ (e i) (s i))
    (hcount : ∀ R : ℝ, 1 ≤ R → ∀ (A : Type) [Fintype A] (u : A ↪ I),
      (∀ i, ‖(s (u i) : ℂ)‖ ≤ R) → (Fintype.card A : ℝ) ≤ C * R ^ m) :
    EigenrowBoundOn hs X π₀ U W C m := by
  classical
  intro R hR J _ y hy hyW hys
  let Low := {i // ‖(s i : ℂ)‖ ≤ R}
  have : Finite Low := by
    by_contra h
    have : Infinite Low := ⟨h⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (C * R ^ m)
    let u := Fin.valEmbedding (n := n) |>.trans (Infinite.natEmbedding Low)
    have hle := hcount R hR (Fin n) (u.trans (Function.Embedding.subtype _))
      (fun i => (u i).property)
    rw [Fintype.card_fin] at hle
    exact hn.not_ge hle
  let : Fintype Low := Fintype.ofFinite Low
  let f : (J → ℂ) →ₗ[ℂ] (Low → ℂ) := LinearMap.pi fun i => (innerₛₗ ℂ (e i.val)).comp (L y)
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    let z := L y a
    have hspan : (Submodule.span ℂ (Set.range e)).topologicalClosure ≤ (ℂ ∙ z)ᗮ := by
      apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_orthogonal _)
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
      by_cases hi : ‖(s i : ℂ)‖ ≤ R
      · exact congrFun ha (⟨i, hi⟩ : Low)
      simp only [z, Fintype.linearCombination_apply, inner_sum, inner_smul_right]
      refine Finset.sum_eq_zero fun j _ => ?_
      obtain ⟨t, ht, hj⟩ := hys j
      rw [(hspec i).orthogonal (norm_canonicalL2RightAction hG) hj.2 (fun heq => hi (heq ▸ ht)),
        mul_zero]
    have hz : z ∈ (ℂ ∙ z)ᗮ := by
      apply hspan
      simp only [z, Fintype.linearCombination_apply]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hcover
        ⟨(hys j).choose_spec.2.1, hyW j⟩)
    have heq : L y a = 0 := inner_self_eq_zero.mp
      (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hz)
    exact hy.linearIndependent.fintypeLinearCombination_injective (heq.trans (map_zero _).symm)
  have hle := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_pi, Module.finrank_pi] at hle
  exact (Nat.cast_le.mpr hle).trans (hcount R hR Low (Function.Embedding.subtype _)
    (fun i => i.property))

/-- The number of low residual eigenrows is bounded polynomially if the combined
boundary rank has such a bound on every finite selection. -/
theorem HasTraceClassCompressions.eigenrowBound_of_thresholds (ht : HasTraceClassCompressions hG S)
    (hU : IsCompact (U : Set Hf)) (hs : SmoothOfRelativeDimension d G.X.hom)
    (hX : let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v;
      Submodule.span ℝ (Set.range X) = ⊤)
    {I : Type} {e : I → E} {s : I → ℝ} (he : Orthonormal ℂ e)
    (hcover : fixedIn π₀ (discretePart π₀) (finiteLevel U : Set H) ⊓ (Cusp)ᗮ ≤
        (Submodule.span ℂ (Set.range e)).topologicalClosure)
    (hspec : ∀ i, SmoothEigenrow hs (normOneTangent hs hG ∘ X) π₀ (e i) (s i))
    {C : ℝ} {m : ℕ} (hC : 0 ≤ C)
    (htr : ∀ R : ℝ, 1 ≤ R → ∀ (A : Type) [Fintype A] (u : A ↪ I),
      (∀ i, ‖(s (u i) : ℂ)‖ ≤ R) → HasThresholdTruncation hG hs X U S (e ∘ u) (s ∘ u) (C * R ^ m)) :
    ∃ (D : ℝ) (n : ℕ), EigenrowBoundOn hs (normOneTangent hs hG ∘ X) π₀ U (Cusp)ᗮ D n := by
  obtain ⟨K, k, hK, hbound⟩ := ht.exists_finrankBound hU hs hX
  refine ⟨C + K * 6 ^ k, max m k, eigenrowBoundOn_of_spanning hcover hspec ?_⟩
  intro R hR A _ u hu
  have hr (i : A) : (s ∘ u) i < (2 * R) ^ 2 := by
    have hi := hu i
    rw [Complex.norm_real, Real.norm_eq_abs] at hi
    exact (le_trans (le_abs_self _) hi).trans_lt (by nlinarith)
  obtain ⟨V, hV, hdim, hfix, hmove⟩ := (htr R hR A u hu).exists_subspace (he.comp u u.injective)
    (fun i => hspec _) (by linarith : 0 < 2 * R) hr
  have hsize := hbound (3 * (2 * R)) (by linarith) V hfix hmove
  rw [show 3 * (2 * R) = 6 * R by ring, mul_pow, ← mul_assoc] at hsize
  rw [add_mul]
  exact hdim.trans (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (le_max_left _ _)) hC)
    (hsize.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (le_max_right _ _)) (by positivity))))

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
