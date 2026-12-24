import Langlands.Analysis.ExponentialTailStrip
import Langlands.TraceFormula.TwistedDiscrete.RankOneTruncationCount
import Langlands.TraceFormula.TwistedDiscrete.ResidualTraceClass

/-! # A discrete trace criterion from rank-one exponential tails -/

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

private theorem mem_span_of_orthogonal_complement {I A : Type*} [NormedAddCommGroup A]
    [InnerProductSpace ℂ A] [CompleteSpace A] {e : I → A} (he : Orthonormal ℂ e)
    (p : I → Prop) [Finite {i // p i}] {x : A}
    (hx : x ∈ (Submodule.span ℂ (Set.range e)).topologicalClosure)
    (ho : ∀ i, ¬ p i → ⟪e i, x⟫_ℂ = 0) :
    x ∈ Submodule.span ℂ (Set.range fun i : {i // p i} => e i.val) := by
  let V := Submodule.span ℂ (Set.range fun i : {i // p i} => e i.val)
  have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let y := V.starProjection x
  let z := x - y
  have hy : y ∈ V := V.starProjection_apply_mem x
  have hz : z ∈ Vᗮ := V.sub_starProjection_mem_orthogonal x
  have hle : (Submodule.span ℂ (Set.range e)).topologicalClosure ≤ (ℂ ∙ z)ᗮ := by
    apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_orthogonal _)
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    by_cases hi : p i
    · exact (V.mem_orthogonal z).mp hz _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · have hv : V ≤ (ℂ ∙ e i)ᗮ := by
        apply Submodule.span_le.mpr
        rintro _ ⟨j, rfl⟩
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
          (he.inner_eq_zero fun hij => hi (hij.symm ▸ j.property))
      exact (inner_sub_right _ _ _).trans (sub_eq_zero.mpr ((ho i hi).trans
        (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hv hy)).symm))
  have hyp : y ∈ (ℂ ∙ z)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    ((V.mem_orthogonal z).mp hz _ hy)
  have hzp : z ∈ (ℂ ∙ z)ᗮ := Submodule.sub_mem _ (hle hx) hyp
  have hzero : x - y = 0 := inner_self_eq_zero.mp
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hzp)
  exact (sub_eq_zero.mp hzero).symm ▸ hy

private theorem finite_of_uniform_bound {I : Type} {C : ℝ}
    (h : ∀ (J : Type) [Fintype J], (J ↪ I) → (Fintype.card J : ℝ) ≤ C) : Finite I := by
  by_contra hi
  have : Infinite I := ⟨hi⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hn' := h (Fin n) (Fin.valEmbedding.trans (Infinite.natEmbedding I))
  rw [Fintype.card_fin] at hn'
  exact hn.not_ge hn'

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

/-- Rank-one spectral data at a fixed level. The full family may be infinite.
Only the boundary values are assumed to satisfy a dimension bound. -/
def HasRankOneResidualExpansion (hs : SmoothOfRelativeDimension d G.X.hom)
    (X : Fin n → smoothModel F d) (U : OpenSubgroup Hf) (S : Submodule ℂ E) [CompleteSpace S] : Prop :=
  ∃ (I B : Type) (_ : NormedAddCommGroup B) (_ : InnerProductSpace ℂ B)
    (e : I → E) (b : I → B) (s r : I → ℝ) (w : ℝ → I → E),
    Orthonormal ℂ e ∧
    fixedIn π₀ (discretePart π₀) (finiteLevel U : Set H) ⊓ (Cusp)ᗮ ≤
      (Submodule.span ℂ (Set.range e)).topologicalClosure ∧
    (∀ i, SmoothEigenrow hs (normOneTangent hs hG ∘ X) π₀ (e i) (s i)) ∧
    (∀ i, ∀ k ∈ U, π₀ (ofFinite F G k) (S.starProjection (e i)) = S.starProjection (e i)) ∧
    (∀ i, w 0 i = e i - S.starProjection (e i)) ∧ HasExponentialTails w b r ∧
    (∀ i j, s i + r i ^ 2 ≠ s j + r j ^ 2 → ⟪b i, b j⟫_ℂ = 0) ∧
    (∀ j (c : ℝ → M), DirectionalFlow hs (X j) c → ∃ A : ℝ, 0 ≤ A ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, w (A * |t|) i ∈ Sᗮ ∧
        ∀ y ∈ S, ⟪w (A * |t|) i, π₀ (ofInfinite F G (c t)) y⟫_ℂ = 0) ∧
    ∃ (D C : ℝ) (m : ℕ), 1 ≤ D ∧ 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
      ∃ V : Submodule ℂ B, FiniteDimensional ℂ V ∧ (Module.finrank ℂ V : ℝ) ≤ C * R ^ m ∧
        ∀ i, ‖(s i : ℂ)‖ ≤ R → s i + r i ^ 2 ≤ (D * R) ^ 2 ∧ b i ∈ V

variable {hG} {S : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))} [CompleteSpace S]
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}

/-- A polynomial bound on the boundary span passes to the level-fixed
residual spectrum by comparison with compressed tests. -/
theorem HasRankOneResidualExpansion.eigenrowBound (h : HasRankOneResidualExpansion hG hs X U S)
    (ht : HasTraceClassCompressions hG S) (hU : IsCompact (U : Set Hf))
    (hX : let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v;
      Submodule.span ℝ (Set.range X) = ⊤) :
    ∃ (C : ℝ) (m : ℕ), EigenrowBoundOn hs (normOneTangent hs hG ∘ X) π₀ U (Cusp)ᗮ C m := by
  classical
  obtain ⟨I, B, iB, hB, e, b, s, r, w, he, hcover, hspec, hfix, hw, hexp, horth, hshift,
    D, C, m, hD, hC, hbd⟩ := h
  obtain ⟨K, k, hK, hk⟩ := ht.exists_rankOneBound hU hs hX
  refine ⟨C + K * D ^ k, max m k, ?_⟩
  intro R hR J _ y hy hyc hys
  obtain ⟨V, hV, hdim, hv⟩ := hbd R hR
  let p (i : I) := ‖(s i : ℂ)‖ ≤ R
  let Low := {i // p i}
  have hcount (A : Type) [Fintype A] (u : A ↪ Low) :
      (Fintype.card A : ℝ) ≤ C * R ^ m + K * (D * R) ^ k := by
    let q (a : A) : I := (u a).val
    have hq : Function.Injective q := Subtype.val_injective.comp u.injective
    have hq' (a : A) := hv (q a) (u a).property
    have hw' (a : A) : w 0 (q a) = e (q a) - S.starProjection (e (q a)) := hw _
    have hexp' : HasExponentialTails (fun t => w t ∘ q) (b ∘ q) (r ∘ q) :=
      ⟨fun a => hexp.1 _, fun t ht v hv i j => hexp.2 t ht v hv _ _⟩
    have ht' : HasRankOneTruncation hG hs X U S (e ∘ q) (b ∘ q) (s ∘ q) (r ∘ q) := by
      refine ⟨?_, fun i j => horth _ _, fun i => hfix _, ?_⟩
      · simpa only [Function.comp_def, hw'] using hexp'.cauchyTail
      · intro a ha j c hc
        obtain ⟨A', hA', hshift'⟩ := hshift j c hc
        have h0 (i : A) : w 0 (q i) ∈ Sᗮ := by
          rw [hw']
          exact S.sub_starProjection_mem_orthogonal _
        have hn := hexp'.negligibleBoundary
          (T := fun t z => π₀ (ofInfinite F G (c t)) z) h0 hA'
          (hshift'.mono fun t ht i => ht (q i)) a ha
        simpa only [Fintype.linearCombination_apply, Function.comp_apply, hw', smul_sub,
          Finset.sum_sub_distrib, map_sum, map_smul] using hn
    have hsize := hk (D * R) (one_le_mul_of_one_le_of_one_le hD hR) A B (e ∘ q) (b ∘ q)
      (s ∘ q) (r ∘ q) (he.comp q hq) (fun i => hspec _) ht' (fun i => (hq' i).1)
    have hle : LinearMap.range (L (b ∘ q)) ≤ V := by
      rintro _ ⟨a, rfl⟩
      rw [Fintype.linearCombination_apply]
      exact V.sum_mem fun i _ => V.smul_mem _ (hq' i).2
    exact hsize.trans (add_le_add ((Nat.cast_le.mpr (Submodule.finrank_mono hle)).trans hdim) le_rfl)
  have : Finite Low := finite_of_uniform_bound hcount
  let : Fintype Low := Fintype.ofFinite Low
  let f (i : Low) := e i.val
  let W := Submodule.span ℂ (Set.range f)
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hym (j : J) : y j ∈ W := by
    obtain ⟨t, ht, hj⟩ := hys j
    refine mem_span_of_orthogonal_complement he p (hcover ⟨hj.1, hyc j⟩) ?_
    intro i hi
    exact (hspec i).orthogonal (norm_canonicalL2RightAction hG) hj.2
      (fun hit => hi (show ‖(s i : ℂ)‖ ≤ R by rw [hit]; exact ht))
  have hy' : Orthonormal ℂ (fun j => (⟨y j, hym j⟩ : W)) := hy
  calc
    _ ≤ (Fintype.card Low : ℝ) := Nat.cast_le.mpr
      (hy'.linearIndependent.fintype_card_le_finrank.trans (finrank_range_le_card (R := ℂ) f))
    _ ≤ C * R ^ m + K * (D * R) ^ k := hcount Low (Function.Embedding.refl Low)
    _ ≤ _ := by
      rw [mul_pow, ← mul_assoc, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (le_max_left _ _)) hC)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (le_max_right _ _)) (by positivity))

/-- The expansion and the truncation subspace may vary with finite level. -/
theorem canonicalTraceClass_of_rankOneResidualExpansion
    {K : Subgroup M} {J : Finset (Fin n)} (hX : AdaptedFrame hs K X J) (hK : IsCompact (K : Set M))
    (h : ∀ U : OpenSubgroup Hf, IsCompact (U : Set Hf) → ∃ (S : Submodule ℂ E) (_ : CompleteSpace S),
      HasTraceClassCompressions hG S ∧ HasRankOneResidualExpansion hG hs X U S) :
    CanonicalDiscreteTraceClass hG := by
  apply (residualCount_iff_canonicalTraceClass hX hK).mp
  intro U hU
  obtain ⟨S, _, ht, he⟩ := h U hU
  exact he.eigenrowBound ht hU hX.1

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
