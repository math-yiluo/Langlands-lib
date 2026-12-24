import Langlands.TraceFormula.TwistedDiscrete.TruncationHeightShift
import Langlands.Global.AdelicCanonicalL2Smoothing

/-! # The family of canonical Arthur projections on a regular ray -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped Topology CategoryTheory.MonObj Pointwise InnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.RestrictionSplitCentre Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces Langlands.Global.AdelicSiegelFactors

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} {K : Subgroup (AdelicGroupPoints F G)}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
local notation "A" => AdelicGroupPoints F G
local notation "μ" => canonicalMeasure F G
local notation "E" => Lp ℂ 2 μ
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "Δ" => simpleRelativeRoots i ν
local notation "ht" => height hi hK hρ
local notation "pr" => canonicalNormOneProjection hG
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "ι" => ofInfinite F G

/-- Projection ranges for the entire nonnegative ray, with simultaneous
control of compressed tests and of right translates. -/
def IsArthurProjectionRay (T₀ v : V T) (S : ℝ → Submodule ℂ E) [∀ a, CompleteSpace (S a)] : Prop :=
  (∀ β ∈ Δ, 0 < eval T β v) ∧
  (∀ a : ℝ, 0 ≤ a → IsCanonicalTruncation hG hi D hK hρ (truncationAlong T₀ v a) (S a) ∧
    HasTraceClassCompressions hG (S a)) ∧
  ∀ a : ℝ, 0 ≤ a → ∀ b : ℝ, 0 ≤ b → ∀ g : A,
    HasTruncationShift hG hi D hK hρ (truncationAlong T₀ v a) (truncationAlong T₀ v b) (pr g) →
      ∀ y ∈ S a, π₀ g y ∈ S b

include hν in
/-- The threshold at the base is independent of the positive direction. -/
theorem exists_arthurProjectionRay :
    ∃ c : ℝ, ∀ T₀ : V T, (∀ β ∈ Δ, c < eval T β T₀) →
      ∀ v : V T, (∀ β ∈ Δ, 0 < eval T β v) →
        ∃ (S : ℝ → Submodule ℂ E) (_ : ∀ a, CompleteSpace (S a)),
          IsArthurProjectionRay hG hi D hK hρ T₀ v S := by
  obtain ⟨c₁, h₁⟩ := exists_traceClassCompressions_truncation hG hi hν D hK hρ
  obtain ⟨c₂, h₂⟩ := exists_truncationNesting hG hi hν D hK hρ
  refine ⟨max c₁ c₂, fun T₀ hT v hv => ?_⟩
  have hr (a : ℝ) (ha : 0 ≤ a) (β) (hβ : β ∈ Δ) :
      max c₁ c₂ < eval T β (truncationAlong T₀ v a) := by
    rw [truncationAlong, map_add, map_smul, smul_eq_mul]
    exact (hT β hβ).trans_le (le_add_of_nonneg_right (mul_nonneg ha (hv β hβ).le))
  choose S iS hS using fun a : ℝ => h₁ (truncationAlong T₀ v (max a 0))
    (fun β hβ => (le_max_left _ _).trans_lt (hr _ (le_max_right _ _) β hβ))
  have hp (a : ℝ) (ha : 0 ≤ a) :
      IsCanonicalTruncation hG hi D hK hρ (truncationAlong T₀ v a) (S a) ∧
        HasTraceClassCompressions hG (S a) := by simpa only [max_eq_left ha] using hS a
  refine ⟨S, iS, hv, hp, fun a ha b hb => ?_⟩
  exact h₂ _ (fun β hβ => (le_max_right _ _).trans_lt (hr a ha β hβ)) _ (hp a ha).1 _ _ (hp b hb).1

variable {hG hi D hK hρ} {T₀ v : V T} {S : ℝ → Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))}
  [∀ a, CompleteSpace (S a)]

/-- Complement of the projection at cutoff `a`. -/
def rayTail (S : ℝ → Submodule ℂ E) [∀ a, CompleteSpace (S a)] (a : ℝ) (x : E) : E :=
  x - (S a).starProjection x

namespace IsArthurProjectionRay

variable (h : IsArthurProjectionRay hG hi D hK hρ T₀ v S)
include h

/-- Each truncation space is stable under the Iwasawa compact. -/
theorem compact_mem {a : ℝ} (ha : 0 ≤ a) {k : A} (hk : k ∈ K) (y : E) (hy : y ∈ S a) :
    π₀ k y ∈ S a := by
  apply h.2.2 a ha a ha k _ y hy
  intro β _ x
  have hk' : (pr k).val = k := congrArg Subtype.val (canonicalNormOneProjection_coe hG
    (⟨k, compactSubgroup_le_normOneSubgroup F G K hK.isCompact hk⟩ : normOneSubgroup F G))
  rw [hk', height, height, hK.height_mul_right _ hk, sub_self, sub_self]

/-- Projection commutes with the compact action, including its finite levels. -/
theorem project_compact {a : ℝ} (ha : 0 ≤ a) {k : A} (hk : k ∈ K) (x : E) :
    (S a).starProjection (π₀ k x) = π₀ k ((S a).starProjection x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (h.compact_mem ha hk _ ((S a).starProjection_apply_mem x))
  intro y hy
  have he : π₀ k (π₀ k⁻¹ y) = y := by
    change (π₀ k * π₀ k⁻¹) y = y
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [← map_sub, ← he, inner_canonicalL2RightAction]
  exact Submodule.starProjection_inner_eq_zero _ _ (h.compact_mem ha (K.inv_mem hk) y hy)

include hν in
theorem mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : S a ≤ S b := by
  have hshift : HasTruncationShift hG hi D hK hρ (truncationAlong T₀ v a)
      (truncationAlong T₀ v b) (pr 1) := by
    intro β hβ x
    rw [map_one, Subgroup.coe_one, mul_one, sub_self, map_zero, truncationAlong, truncationAlong,
      add_sub_add_left_eq_sub, ← sub_smul, map_smul, smul_eq_mul]
    exact mul_nonneg (sub_nonneg.mpr hab) (fullWeight_pos_of_simple_pos hG hi hν D h.1 hβ).le
  intro y hy
  have he := h.2.2 a ha b (ha.trans hab) _ hshift y hy
  rwa [map_one, Module.End.one_apply] at he

include hν in
/-- The overlap of two tails is the one-cutoff pairing at the larger cutoff. -/
theorem tail_pairing {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : E) :
    ⟪rayTail S a x, rayTail S b y⟫_ℂ = ⟪rayTail S (max a b) x, rayTail S (max a b) y⟫_ℂ := by
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]
    have he (u : ℝ) (hu : S u ≤ S b) : ⟪rayTail S u x, rayTail S b y⟫_ℂ = ⟪x, rayTail S b y⟫_ℂ := by
      unfold rayTail
      rw [inner_sub_left, Submodule.inner_right_of_mem_orthogonal
        (hu ((S u).starProjection_apply_mem x)) (Submodule.sub_starProjection_mem_orthogonal y), sub_zero]
    rw [he a (h.mono hν ha hab), he b le_rfl]
  · rw [max_eq_left hba]
    have he (u : ℝ) (hu : S u ≤ S a) : ⟪rayTail S a x, rayTail S u y⟫_ℂ = ⟪rayTail S a x, y⟫_ℂ := by
      unfold rayTail
      rw [inner_sub_right, Submodule.starProjection_inner_eq_zero _ _
        (hu ((S u).starProjection_apply_mem y)), sub_zero]
    rw [he b (h.mono hν hb hba), he a le_rfl]

include hν in
/-- The deeper tail is orthogonal to the original range and its small translates. -/
theorem shifted_orthogonality (hmax : IsMaximalCompactSubgroup F G K)
    {d : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom} {X : InfiniteAdelicGroupPoints.smoothModel F d} {c : ℝ → M}
    (hc : DirectionalFlow hs X c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x : E, rayTail S (B * |t|) x ∈ (S 0)ᗮ ∧
      ∀ y ∈ S 0, ⟪rayTail S (B * |t|) x, π₀ (ι (c t)) y⟫_ℂ = 0 := by
  obtain ⟨B, hB, hh⟩ := exists_linear_truncationShift hG hi hν D hK hρ hs hmax h.1 hc
  refine ⟨B, hB, ?_⟩
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with t ht'
  have ht₀ := mul_nonneg hB (abs_nonneg t)
  have hshift := hh t ht' T₀
  intro x
  refine ⟨Submodule.orthogonal_le (h.mono hν le_rfl ht₀)
    (Submodule.sub_starProjection_mem_orthogonal x), fun y hy => ?_⟩
  apply Submodule.starProjection_inner_eq_zero
  apply h.2.2 0 le_rfl _ ht₀ _ _ y hy
  simpa only [truncationAlong, zero_smul, add_zero] using hshift

end IsArthurProjectionRay
end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
