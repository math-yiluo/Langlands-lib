import Langlands.Topology.Polyhedral.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! # Derived and barycentric subdivisions of finite polytopal complexes -/

noncomputable section
open Set Filter Topology AffineMap
open scoped Classical

namespace Langlands.Topology.Polyhedral

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

section Hull
variable {ι : Type*} {b : ι → V} {x y z : V}

/-- Convex combinations of the points `b i`, `i ∈ s`, with all weights positive. -/
def openHull (b : ι → V) (s : Finset ι) : Set V :=
  {x | ∃ w : ι → ℝ, (∀ i ∈ s, 0 < w i) ∧ ∑ i ∈ s, w i = 1 ∧ ∑ i ∈ s, w i • b i = x}

theorem mem_openHull_singleton {i : ι} : x ∈ openHull b {i} ↔ x = b i := by
  constructor
  · rintro ⟨w, -, h1, rfl⟩
    rw [Finset.sum_singleton] at h1 ⊢
    rw [h1, one_smul]
  · rintro rfl
    exact ⟨fun _ => 1, by simp, by simp, by simp⟩

theorem openHull_nonempty {s : Finset ι} (h : (openHull b s).Nonempty) : s.Nonempty := by
  obtain ⟨_, w, -, h1, -⟩ := h
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  simp at h1

theorem openHull_subset_convexHull (s : Finset ι) :
    openHull b s ⊆ convexHull ℝ (b '' (s : Set ι)) := by
  rintro _ ⟨w, hw, h1, rfl⟩
  exact (convex_convexHull ℝ _).sum_mem (fun i hi => (hw i hi).le) h1
    (fun i hi => subset_convexHull ℝ _ (mem_image_of_mem b hi))

/-- Weights of a point of the convex hull of finitely many points. -/
theorem exists_weights_of_mem_convexHull {s : Finset ι}
    (hx : x ∈ convexHull ℝ (b '' (s : Set ι))) : ∃ w : ι → ℝ, (∀ i ∈ s, 0 ≤ w i) ∧
      ∑ i ∈ s, w i = 1 ∧ ∑ i ∈ s, w i • b i = x := by
  let T : Set V := {x | ∃ w : ι → ℝ, (∀ i ∈ s, 0 ≤ w i) ∧ ∑ i ∈ s, w i = 1 ∧
    ∑ i ∈ s, w i • b i = x}
  have hT : convexHull ℝ (b '' (s : Set ι)) ⊆ T := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨j, hj, rfl⟩
      refine ⟨fun i => if i = j then 1 else 0, fun i _ => by positivity, ?_, ?_⟩
      · simp [Finset.sum_ite_eq', Finset.mem_coe.mp hj]
      · simp only [ite_smul, one_smul, zero_smul]
        simp [Finset.sum_ite_eq', Finset.mem_coe.mp hj]
    · rintro _ ⟨w, hw0, hw1, rfl⟩ _ ⟨v, hv0, hv1, rfl⟩ a c ha hc hac
      refine ⟨fun i => a * w i + c * v i, fun i hi => by
        have := hw0 i hi; have := hv0 i hi; positivity, ?_, ?_⟩
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hw1, hv1]; simpa using hac
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
  exact hT hx

/-- Every point of the convex hull lies in the open hull of a subfamily. -/
theorem exists_openHull_of_mem_convexHull {s : Finset ι}
    (hx : x ∈ convexHull ℝ (b '' (s : Set ι))) : ∃ r ⊆ s, x ∈ openHull b r := by
  obtain ⟨w, hw0, hw1, rfl⟩ := exists_weights_of_mem_convexHull hx
  refine ⟨s.filter (fun i => 0 < w i), Finset.filter_subset _ _, w,
    fun i hi => (Finset.mem_filter.mp hi).2, ?_, ?_⟩
  · rw [Finset.sum_filter_of_ne (fun i hi h => lt_of_le_of_ne (hw0 i hi) (Ne.symm h)), hw1]
  · rw [Finset.sum_filter_of_ne]
    intro i hi h
    refine lt_of_le_of_ne (hw0 i hi) (fun he => h ?_)
    rw [← he, zero_smul]

/-- A point of an open segment between two open hulls lies in the open hull of the union. -/
theorem openHull_openSegment [DecidableEq ι] {r s : Finset ι} (hx : x ∈ openHull b r) (hy : y ∈ openHull b s)
    (hz : z ∈ openSegment ℝ x y) : z ∈ openHull b (r ∪ s) := by
  obtain ⟨w, hw0, hw1, rfl⟩ := hx
  obtain ⟨v, hv0, hv1, rfl⟩ := hy
  obtain ⟨a, c, ha, hc, hac, rfl⟩ := hz
  refine ⟨fun i => a * (if i ∈ r then w i else 0) + c * (if i ∈ s then v i else 0), ?_, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · have h1 : 0 < a * w i := mul_pos ha (hw0 i h)
      have h2 : 0 ≤ c * (if i ∈ s then v i else 0) := by
        split_ifs with h'
        · exact (mul_pos hc (hv0 i h')).le
        · simp
      simp only [h, ite_true]; linarith
    · have h1 : 0 < c * v i := mul_pos hc (hv0 i h)
      have h2 : 0 ≤ a * (if i ∈ r then w i else 0) := by
        split_ifs with h'
        · exact (mul_pos ha (hw0 i h')).le
        · simp
      simp only [h, ite_true]; linarith
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_mem,
      Finset.sum_ite_mem, Finset.union_inter_cancel_left, Finset.union_inter_cancel_right,
      hw1, hv1, mul_one, mul_one, hac]
  · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, ite_smul,
      zero_smul]
    rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.union_inter_cancel_left,
      Finset.union_inter_cancel_right]

/-- Splitting off one index. -/
theorem mem_openHull_insert [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s) (hs : s.Nonempty) :
    x ∈ openHull b (insert i s) ↔ ∃ y ∈ openHull b s, x ∈ openSegment ℝ (b i) y := by
  constructor
  · rintro ⟨w, hw0, hw1, rfl⟩
    rw [Finset.sum_insert hi] at hw1
    have hc : 0 < ∑ j ∈ s, w j :=
      Finset.sum_pos (fun j hj => hw0 j (Finset.mem_insert_of_mem hj)) hs
    set c := ∑ j ∈ s, w j with hcdef
    refine ⟨∑ j ∈ s, (w j / c) • b j, ⟨fun j => w j / c,
      fun j hj => div_pos (hw0 j (Finset.mem_insert_of_mem hj)) hc, ?_, rfl⟩, ?_⟩
    · rw [← Finset.sum_div, div_self hc.ne']
    · refine ⟨w i, c, hw0 i (Finset.mem_insert_self _ _), hc, hw1, ?_⟩
      rw [Finset.sum_insert hi, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, mul_div_cancel₀ _ hc.ne']
  · rintro ⟨y, hy, hx⟩
    have h := openHull_openSegment (mem_openHull_singleton.mpr rfl) hy hx
    rwa [Finset.singleton_union] at h

/-- Two open segments from a relative interior point to non-interior points of a convex set
meet only if the endpoints coincide. -/
theorem mem_intrinsicInterior_of_smul_sub {A : Set V} (hA : Convex ℝ A) {p y z : V} {c c' : ℝ}
    (hp : p ∈ intrinsicInterior ℝ A) (hy : y ∈ A) (key : c' • (z - p) = c • (y - p))
    (hc : 0 < c) (hlt : c < c') : z ∈ intrinsicInterior ℝ A := by
  have hc' : 0 < c' := hc.trans hlt
  have hz : z = lineMap p y (c / c') := by
    rw [lineMap_apply_module', div_eq_inv_mul, mul_smul, ← key, smul_smul,
      inv_mul_cancel₀ hc'.ne', one_smul, sub_add_cancel]
  rw [hz]
  exact hA.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hp
    (subset_intrinsicClosure hy)
    (lineMap_mem_openSegment ℝ p y ⟨div_pos hc hc', (div_lt_one hc').mpr hlt⟩)

theorem eq_of_mem_openSegment {A : Set V} (hA : Convex ℝ A) {p x y z : V}
    (hp : p ∈ intrinsicInterior ℝ A) (hy : y ∈ A) (hz : z ∈ A)
    (hy' : y ∉ intrinsicInterior ℝ A) (hz' : z ∉ intrinsicInterior ℝ A)
    (h1 : x ∈ openSegment ℝ p y) (h2 : x ∈ openSegment ℝ p z) : y = z := by
  obtain ⟨a, c, ha, hc, hac, rfl⟩ := h1
  obtain ⟨a', c', ha', hc', hac', he⟩ := h2
  obtain rfl : a = 1 - c := by linarith
  obtain rfl : a' = 1 - c' := by linarith
  have key : c' • (z - p) = c • (y - p) := by
    linear_combination (norm := module) he
  rcases lt_trichotomy c c' with h | h | h
  · exact (hz' (mem_intrinsicInterior_of_smul_sub hA hp hy key hc h)).elim
  · subst h
    exact (sub_left_injective (smul_right_injective V hc.ne' key)).symm
  · exact (hy' (mem_intrinsicInterior_of_smul_sub hA hp hz key.symm hc' h)).elim

variable [FiniteDimensional ℝ V]

/-- Positive convex combinations lie in the relative interior of the convex hull. -/
theorem openHull_subset_intrinsicInterior (s : Finset ι) :
    openHull b s ⊆ intrinsicInterior ℝ (convexHull ℝ (b '' (s : Set ι))) := by
  intro x hx
  have hs : s.Nonempty := openHull_nonempty ⟨x, hx⟩
  have hne : (convexHull ℝ (b '' (s : Set ι))).Nonempty :=
    ((Finset.coe_nonempty.mpr hs).image b).mono (subset_convexHull ℝ _)
  obtain ⟨q, hq⟩ := hne.intrinsicInterior (convex_convexHull ℝ _)
  obtain ⟨w, hw0, hw1, rfl⟩ := hx
  obtain ⟨u, hu0, hu1, rfl⟩ := exists_weights_of_mem_convexHull (intrinsicInterior_subset hq)
  obtain ⟨j, hj, hmin⟩ := s.exists_min_image w hs
  have hwj : w j ≤ 1 := hw1 ▸ Finset.single_le_sum (fun i hi => (hw0 i hi).le) hj
  have hu : ∀ i ∈ s, u i ≤ 1 := fun i hi => hu1 ▸ Finset.single_le_sum hu0 hi
  set t := w j / 2 with ht
  have ht0 : 0 < t := by have := hw0 j hj; positivity
  have ht1 : t < 1 := by linarith
  have h1t : (1 - t) ≠ 0 := by linarith
  let z := ∑ i ∈ s, ((w i - t * u i) / (1 - t)) • b i
  have hz : z ∈ convexHull ℝ (b '' (s : Set ι)) := by
    refine (convex_convexHull ℝ _).sum_mem (fun i hi => ?_) ?_
      (fun i hi => subset_convexHull ℝ _ (mem_image_of_mem b hi))
    · have := hmin i hi; have := hu i hi; have := hu0 i hi
      apply div_nonneg _ (by linarith)
      nlinarith
    · rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, hu1, mul_one,
        div_self h1t]
  have hx : t • ∑ i ∈ s, u i • b i + (1 - t) • z = ∑ i ∈ s, w i • b i := by
    have : (1 - t) • z = ∑ i ∈ s, w i • b i - t • ∑ i ∈ s, u i • b i := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, smul_smul, mul_div_cancel₀ _ h1t, sub_smul]
    rw [this, add_sub_cancel]
  apply (convex_convexHull ℝ _).openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
    hq (subset_intrinsicClosure hz)
  exact ⟨t, 1 - t, ht0, by linarith, by ring, hx⟩

end Hull

/-- The barycentre of a set with finitely many extreme points: the average of its extreme
points. (The value `0` for a set with infinitely many extreme points is a junk value.) -/
def barycentre (A : Set V) : V :=
  if h : (A.extremePoints ℝ).Finite then (h.toFinset.card : ℝ)⁻¹ • ∑ v ∈ h.toFinset, v else 0

namespace Complex
variable [FiniteDimensional ℝ V] {K : Complex V}

/-- A nonempty finite chain of faces has a largest member. -/
theorem exists_top {σ : Finset K.Face} (hn : σ.Nonempty)
    (hc : IsChain (· ≤ ·) (σ : Set K.Face)) : ∃ F ∈ σ, ∀ G ∈ σ, G ≤ F := by
  obtain ⟨F, hF⟩ := σ.exists_maximal hn
  refine ⟨F, hF.prop, fun G hG => ?_⟩
  by_cases h : G = F
  · rw [h]
  · rcases hc (Finset.mem_coe.mpr hG) (Finset.mem_coe.mpr hF.prop) h with h' | h'
    · exact h'
    · exact hF.le_of_ge hG h'

theorem Face.openSegment_subset_region (F : K.Face) {p y : V} (hp : p ∈ F.region)
    (hy : y ∈ F.val) : openSegment ℝ p y ⊆ F.region :=
  F.convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior hp
    (subset_intrinsicClosure hy)

theorem eq_singleton_of_erase {σ : Finset K.Face} {F : K.Face} (hF : F ∈ σ)
    (hs : ¬ (σ.erase F).Nonempty) : σ = {F} := by
  rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hs
  rcases hs with rfl | h
  · simp at hF
  · exact h

section Derived
variable {b : K.Face → V} (hb : ∀ F, b F ∈ F.region)
include hb

theorem convexHull_subset_face {σ : Finset K.Face} {F : K.Face} (hle : ∀ G ∈ σ, G ≤ F) :
    convexHull ℝ (b '' (σ : Set K.Face)) ⊆ F.val :=
  convexHull_min (by rintro _ ⟨G, hG, rfl⟩; exact hle G hG (G.region_subset (hb G))) F.convex

/-- An open hull of a chain lies in the open face of its top. -/
theorem openHull_subset_region {σ : Finset K.Face} {F : K.Face} (hF : F ∈ σ)
    (hle : ∀ G ∈ σ, G ≤ F) : openHull b σ ⊆ F.region := by
  intro x hx
  by_cases hs : (σ.erase F).Nonempty
  · rw [← Finset.insert_erase hF, mem_openHull_insert (Finset.notMem_erase F σ) hs] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    exact F.openSegment_subset_region (hb F) (convexHull_subset_face hb
      (fun G hG => hle G (Finset.mem_of_mem_erase hG)) (openHull_subset_convexHull _ hy)) hxy
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hs
    rcases hs with rfl | rfl
    · simp at hF
    · rw [mem_openHull_singleton.mp hx]; exact hb F

/-- Removing the top of a chain from an open hull. -/
theorem openHull_split {σ : Finset K.Face} {F : K.Face} (hF : F ∈ σ) (hle : ∀ G ∈ σ, G ≤ F)
    (hs : (σ.erase F).Nonempty) (hc : IsChain (· ≤ ·) (σ : Set K.Face)) {x : V}
    (hx : x ∈ openHull b σ) : ∃ y ∈ openHull b (σ.erase F),
      x ∈ openSegment ℝ (b F) y ∧ y ∈ F.val ∧ y ∉ F.region := by
  rw [← Finset.insert_erase hF, mem_openHull_insert (Finset.notMem_erase F σ) hs] at hx
  obtain ⟨y, hy, hxy⟩ := hx
  refine ⟨y, hy, hxy, convexHull_subset_face hb (fun G hG => hle G (Finset.mem_of_mem_erase hG))
    (openHull_subset_convexHull _ hy), fun h => ?_⟩
  obtain ⟨G, hG, hGle⟩ := exists_top hs (hc.mono (Finset.coe_subset.mpr (Finset.erase_subset F σ)))
  exact Finset.ne_of_mem_erase hG (Face.eq_of_mem (openHull_subset_region hb hG hGle hy) h)

/-- Open hulls of distinct chains are disjoint. -/
theorem openHull_inj {σ τ : Finset K.Face} (hσ : IsChain (· ≤ ·) (σ : Set K.Face))
    (hτ : IsChain (· ≤ ·) (τ : Set K.Face)) {x : V} (hx : x ∈ openHull b σ)
    (hy : x ∈ openHull b τ) : σ = τ := by
  induction σ using Finset.strongInduction generalizing τ x with
  | H σ ih =>
  obtain ⟨F, hF, hFle⟩ := exists_top (openHull_nonempty ⟨x, hx⟩) hσ
  obtain ⟨G, hG, hGle⟩ := exists_top (openHull_nonempty ⟨x, hy⟩) hτ
  obtain rfl : F = G :=
    Face.eq_of_mem (openHull_subset_region hb hF hFle hx) (openHull_subset_region hb hG hGle hy)
  by_cases hs : (σ.erase F).Nonempty <;> by_cases ht : (τ.erase F).Nonempty
  · obtain ⟨y, hy1, hxy, hyF, hyF'⟩ := openHull_split hb hF hFle hs hσ hx
    obtain ⟨z, hz1, hxz, hzF, hzF'⟩ := openHull_split hb hG hGle ht hτ hy
    obtain rfl := eq_of_mem_openSegment F.convex (hb F) hyF hzF hyF' hzF' hxy hxz
    have := ih (σ.erase F) (Finset.erase_ssubset hF)
      (hσ.mono (Finset.coe_subset.mpr (Finset.erase_subset F σ)))
      (hτ.mono (Finset.coe_subset.mpr (Finset.erase_subset F τ))) hy1 hz1
    rw [← Finset.insert_erase hF, ← Finset.insert_erase hG, this]
  · obtain ⟨y, -, hxy, -, hyF'⟩ := openHull_split hb hF hFle hs hσ hx
    rw [eq_singleton_of_erase hG ht, mem_openHull_singleton] at hy
    subst hy
    exact (hyF' (left_mem_openSegment_iff.mp hxy ▸ hb F)).elim
  · obtain ⟨z, -, hxz, -, hzF'⟩ := openHull_split hb hG hGle ht hτ hy
    rw [eq_singleton_of_erase hF hs, mem_openHull_singleton] at hx
    subst hx
    exact (hzF' (left_mem_openSegment_iff.mp hxz ▸ hb F)).elim
  · rw [eq_singleton_of_erase hF hs, eq_singleton_of_erase hG ht]

/-- Every point of an open face lies in the open hull of a chain with that face on top. -/
theorem exists_chain (F : K.Face) {x : V} (hx : x ∈ F.region) :
    ∃ σ : Finset K.Face, IsChain (· ≤ ·) (σ : Set K.Face) ∧ F ∈ σ ∧ (∀ G ∈ σ, G ≤ F) ∧
      x ∈ openHull b σ := by
  induction F using WellFoundedLT.induction generalizing x with
  | _ F ih =>
  by_cases hxb : x = b F
  · refine ⟨{F}, Set.Subsingleton.isChain (by simp), Finset.mem_singleton_self F,
      fun G hG => (Finset.mem_singleton.mp hG).le, mem_openHull_singleton.mpr hxb⟩
  let S : Set ℝ := {t | 1 ≤ t ∧ lineMap (b F) x t ∈ F.val}
  have hcont : Continuous (lineMap (b F) x : ℝ → V) :=
    (lineMap (k := ℝ) (b F) x).continuous_of_finiteDimensional
  have hSc : IsClosed S := isClosed_Ici.inter (F.compact.isClosed.preimage hcont)
  obtain ⟨R, hR⟩ := F.compact.isBounded.subset_closedBall (b F)
  have hd : 0 < dist (b F) x := dist_pos.mpr (Ne.symm hxb)
  have hSb : Bornology.IsBounded S := by
    refine (Metric.isBounded_Icc (1 : ℝ) (R / dist (b F) x)).subset fun t ht => ⟨ht.1, ?_⟩
    have h := Metric.mem_closedBall.mp (hR ht.2)
    rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1])] at h
    rw [le_div_iff₀ hd]; exact h
  have hSne : S.Nonempty := ⟨1, le_rfl, by rw [lineMap_apply_one]; exact F.region_subset hx⟩
  obtain ⟨μ, hμS, hμmax⟩ := (Metric.isCompact_of_isClosed_isBounded hSc hSb).exists_isGreatest hSne
  obtain ⟨G, hG⟩ := mem_support.mp (F.subset_support hμS.2)
  have hGF : G ≤ F := Face.le_of_mem hG hμS.2
  have hμ0 : 0 < μ := lt_of_lt_of_le one_pos hμS.1
  have hGne : G ≠ F := by
    intro hGF'
    rw [hGF'] at hG
    have he := extend_ray hG (subset_affineSpan ℝ _ (F.region_subset (hb F)))
    obtain ⟨t, ht, htF⟩ := ((show ∀ᶠ t in 𝓝[>] (1 : ℝ), 1 < t from self_mem_nhdsWithin).and
      (he.filter_mono nhdsWithin_le_nhds)).exists
    rw [lineMap_lineMap_right] at htF
    have h1 : t * μ ∈ S := ⟨by nlinarith [hμS.1], htF⟩
    have h2 := hμmax h1
    nlinarith
  have hGlt : G < F := lt_of_le_of_ne hGF hGne
  obtain ⟨τ, hτc, hGτ, hτle, hyτ⟩ := ih G hGlt hG
  have hμ1 : 1 < μ := by
    refine lt_of_le_of_ne hμS.1 fun h => hGne (Face.eq_of_mem hG ?_)
    rw [← h, lineMap_apply_one]; exact hx
  have hFτ : F ∉ τ := fun h => lt_irrefl _ (hGlt.trans_le (hτle F h))
  refine ⟨insert F τ, ?_, Finset.mem_insert_self F τ, ?_, ?_⟩
  · rw [Finset.coe_insert]
    exact hτc.insert fun H hH _ => Or.inr ((hτle H hH).trans hGF)
  · intro H hH
    rcases Finset.mem_insert.mp hH with rfl | hH
    · exact le_rfl
    · exact (hτle H hH).trans hGF
  · refine (mem_openHull_insert hFτ ⟨G, hGτ⟩).mpr ⟨_, hyτ, ?_⟩
    have h := lineMap_mem_openSegment ℝ (b F) (lineMap (b F) x μ)
      (show μ⁻¹ ∈ Ioo (0 : ℝ) 1 from ⟨inv_pos.mpr hμ0, inv_lt_one_of_one_lt₀ hμ1⟩)
    rwa [lineMap_lineMap_right, inv_mul_cancel₀ hμ0.ne', lineMap_apply_one] at h

end Derived

/-- The derived subdivision with respect to chosen relative interior points: its closed
cells are the convex hulls of the chosen points of the chains of faces. -/
def derived (K : Complex V) (b : K.Face → V) (hb : ∀ F, b F ∈ F.region) : Complex V where
  cells := {A | ∃ σ : Finset K.Face, σ.Nonempty ∧ IsChain (· ≤ ·) (σ : Set K.Face) ∧
    A = convexHull ℝ (b '' (σ : Set K.Face))}
  finite := by
    apply (Set.finite_range (fun σ : Finset K.Face => convexHull ℝ (b '' (σ : Set K.Face)))).subset
    rintro _ ⟨σ, -, -, rfl⟩; exact ⟨σ, rfl⟩
  nonempty := by
    rintro _ ⟨σ, hn, -, rfl⟩
    exact ((Finset.coe_nonempty.mpr hn).image b).mono (subset_convexHull ℝ _)
  convex := by rintro _ ⟨σ, -, -, rfl⟩; exact convex_convexHull ℝ _
  compact := by rintro _ ⟨σ, -, -, rfl⟩; exact (σ.finite_toSet.image b).isCompact_convexHull (𝕜 := ℝ)
  inter := by
    rintro _ ⟨σ, -, hσ, rfl⟩ _ ⟨τ, -, hτ, rfl⟩
    refine ⟨inter_subset_left, ?_⟩
    intro u hu v hv z hz h
    obtain ⟨ρu, hρu, hu'⟩ := exists_openHull_of_mem_convexHull hu
    obtain ⟨ρv, hρv, hv'⟩ := exists_openHull_of_mem_convexHull hv
    obtain ⟨ρz, hρz, hz'⟩ := exists_openHull_of_mem_convexHull hz.2
    have he := openHull_inj hb (hσ.mono (Finset.coe_subset.mpr (Finset.union_subset hρu hρv)))
      (hτ.mono (Finset.coe_subset.mpr hρz)) (openHull_openSegment hu' hv' h) hz'
    have hsub : ∀ ρ ⊆ ρu ∪ ρv, convexHull ℝ (b '' (ρ : Set K.Face)) ⊆
        convexHull ℝ (b '' (τ : Set K.Face)) := fun ρ hρ =>
      convexHull_mono (image_mono (Finset.coe_subset.mpr (hρ.trans (he ▸ hρz))))
    exact ⟨hu, hsub ρu Finset.subset_union_left (openHull_subset_convexHull _ hu')⟩
  cover := by
    rintro _ ⟨σ, -, hσ, rfl⟩ x hx
    obtain ⟨ρ, hρ, hx'⟩ := exists_openHull_of_mem_convexHull hx
    exact ⟨_, ⟨ρ, openHull_nonempty ⟨x, hx'⟩, hσ.mono (Finset.coe_subset.mpr hρ), rfl⟩,
      openHull_subset_intrinsicInterior ρ hx'⟩

section Derived
variable {b : K.Face → V} {hb : ∀ F, b F ∈ F.region}

/-- The open cell of a chain is its open hull. -/
theorem derived_region {C : (K.derived b hb).Face} {σ : Finset K.Face}
    (hσ : IsChain (· ≤ ·) (σ : Set K.Face)) (hC : C.val = convexHull ℝ (b '' (σ : Set K.Face))) :
    C.region = openHull b σ := by
  refine subset_antisymm (fun x hx => ?_) (fun x hx => by
    change x ∈ intrinsicInterior ℝ C.val; rw [hC]; exact openHull_subset_intrinsicInterior σ hx)
  change x ∈ intrinsicInterior ℝ C.val at hx
  rw [hC] at hx
  obtain ⟨ρ, hρ, hxρ⟩ := exists_openHull_of_mem_convexHull (intrinsicInterior_subset hx)
  suffices h : σ ⊆ ρ by rwa [subset_antisymm hρ h] at hxρ
  intro F hF
  obtain ⟨z, hz, hxz⟩ := extend_segment hx
    (subset_affineSpan ℝ _ (subset_convexHull ℝ _ (mem_image_of_mem b hF)))
  obtain ⟨ρ', hρ', hzρ'⟩ := exists_openHull_of_mem_convexHull hz
  have h := openHull_openSegment (mem_openHull_singleton.mpr rfl) hzρ' hxz
  have he := openHull_inj hb (hσ.mono (Finset.coe_subset.mpr hρ))
    (hσ.mono (Finset.coe_subset.mpr (Finset.union_subset (Finset.singleton_subset_iff.mpr hF) hρ')))
    hxρ h
  rw [he]; exact Finset.mem_union_left _ (Finset.mem_singleton_self F)

/-- The derived complex subdivides the original one. -/
theorem derived_refines (K : Complex V) (b : K.Face → V) (hb : ∀ F, b F ∈ F.region) :
    Refines (K.derived b hb) K where
  support_eq := by
    ext x
    constructor
    · rintro ⟨_, ⟨σ, hn, hσ, rfl⟩, hx⟩
      obtain ⟨F, -, hFle⟩ := exists_top hn hσ
      exact F.subset_support (convexHull_subset_face hb hFle hx)
    · intro hx
      obtain ⟨F, hF⟩ := mem_support.mp hx
      obtain ⟨σ, hσ, hFσ, -, hxσ⟩ := exists_chain hb F hF
      exact ⟨_, ⟨σ, ⟨F, hFσ⟩, hσ, rfl⟩, openHull_subset_convexHull σ hxσ⟩
  contains := by
    intro C
    obtain ⟨σ, hn, hσ, hC⟩ := C.property
    obtain ⟨F, hF, hFle⟩ := exists_top hn hσ
    exact ⟨F, (derived_region hσ hC).symm ▸ openHull_subset_region hb hF hFle⟩

/-- The carrier of a derived cell is the top of its chain. -/
theorem derived_carrier {C : (K.derived b hb).Face} {σ : Finset K.Face}
    (hσ : IsChain (· ≤ ·) (σ : Set K.Face)) (hC : C.val = convexHull ℝ (b '' (σ : Set K.Face)))
    {F : K.Face} (hF : F ∈ σ) (hle : ∀ G ∈ σ, G ≤ F) :
    (K.derived_refines b hb).carrier C = F :=
  (K.derived_refines b hb).carrier_eq.mpr
    ((derived_region hσ hC).symm ▸ openHull_subset_region hb hF hle)

/-- The vertices of a derived cell are the chosen points of its chain. -/
theorem derived_extremePoints {C : (K.derived b hb).Face} {σ : Finset K.Face}
    (hσ : IsChain (· ≤ ·) (σ : Set K.Face)) (hC : C.val = convexHull ℝ (b '' (σ : Set K.Face))) :
    C.val.extremePoints ℝ = b '' (σ : Set K.Face) := by
  rw [hC]
  refine subset_antisymm extremePoints_convexHull_subset ?_
  rintro _ ⟨G, hG, rfl⟩
  refine mem_extremePoints.mpr ⟨subset_convexHull ℝ _ (mem_image_of_mem b hG),
    fun u hu v hv h => ?_⟩
  obtain ⟨ρu, hρu, hu'⟩ := exists_openHull_of_mem_convexHull hu
  obtain ⟨ρv, hρv, hv'⟩ := exists_openHull_of_mem_convexHull hv
  have he := openHull_inj hb (hσ.mono (Finset.coe_subset.mpr (Finset.union_subset hρu hρv)))
    (hσ.mono (Finset.coe_subset.mpr (Finset.singleton_subset_iff.mpr hG)))
    (openHull_openSegment hu' hv' h) (mem_openHull_singleton.mpr rfl)
  have hu1 : ρu = {G} := (openHull_nonempty ⟨u, hu'⟩).subset_singleton_iff.mp
    (he ▸ Finset.subset_union_left)
  have hv1 : ρv = {G} := (openHull_nonempty ⟨v, hv'⟩).subset_singleton_iff.mp
    (he ▸ Finset.subset_union_right)
  rw [hu1, mem_openHull_singleton] at hu'
  rw [hv1, mem_openHull_singleton] at hv'
  exact ⟨hu', hv'⟩

end Derived

section Chains
variable {b : K.Face → V}

/-- A point of a face lying in the affine span of a smaller face lies in that face. -/
theorem Face.mem_of_mem_affineSpan {F G : K.Face} (h : G ≤ F) {x : V} (hx : x ∈ F.val)
    (hxa : x ∈ affineSpan ℝ G.val) : x ∈ G.val := by
  obtain ⟨y, hy⟩ := G.region_nonempty
  obtain ⟨z, hz, hyz⟩ := extend_segment hy hxa
  exact (Face.extreme h).left_mem_of_mem_openSegment hx (h hz) (G.region_subset hy) hyz

/-- A choice of relative interior points of the faces is injective. -/
theorem injective_of_mem_region (hb : ∀ F, b F ∈ F.region) : Function.Injective b :=
  fun F G h => Face.eq_of_mem (hb F) (by rw [h]; exact hb G)

/-- Relative interior points chosen along a chain of faces are affinely independent. -/
theorem affineIndepOn_chain (hb : ∀ F, b F ∈ F.region) (σ : Finset K.Face)
    (hσ : IsChain (· ≤ ·) (σ : Set K.Face)) : AffineIndepOn ℝ b (σ : Set K.Face) := by
  induction σ using Finset.strongInduction with
  | H σ ih =>
    rcases σ.eq_empty_or_nonempty with rfl | hn
    · simp
    obtain ⟨F, hF, hle⟩ := exists_top hn hσ
    have hσ' : IsChain (· ≤ ·) ((σ.erase F : Finset K.Face) : Set K.Face) :=
      hσ.mono (Finset.coe_subset.mpr (Finset.erase_subset F σ))
    have hins : (σ : Set K.Face) = insert F ((σ.erase F : Finset K.Face) : Set K.Face) := by
      rw [Finset.coe_erase, insert_sdiff_singleton, insert_eq_of_mem (Finset.mem_coe.mpr hF)]
    rw [hins]
    refine (ih _ (Finset.erase_ssubset hF) hσ').insert fun hmem => ?_
    rcases (σ.erase F).eq_empty_or_nonempty with he | hn'
    · rw [he, Finset.coe_empty, image_empty, AffineSubspace.span_empty] at hmem
      exact AffineSubspace.notMem_bot ℝ V _ hmem
    obtain ⟨G, hG, hGle⟩ := exists_top hn' hσ'
    have hsub : b '' ((σ.erase F : Finset K.Face) : Set K.Face) ⊆ G.val := by
      rintro _ ⟨H, hH, rfl⟩
      exact hGle H hH (H.region_subset (hb H))
    have hGF : G ≤ F := hle G (Finset.mem_of_mem_erase hG)
    have h1 : b F ∈ G.val :=
      Face.mem_of_mem_affineSpan hGF (F.region_subset (hb F)) (affineSpan_mono ℝ hsub hmem)
    exact Finset.ne_of_mem_erase hG (le_antisymm hGF (Face.le_of_mem (hb F) h1))

end Chains

section Simplex
variable {b : K.Face → V} {hb : ∀ F, b F ∈ F.region}

/-- Each cell of a derived subdivision is a simplex: its vertices are affinely independent. -/
theorem derived_affineIndepOn (C : (K.derived b hb).Face) :
    AffineIndepOn ℝ id (C.val.extremePoints ℝ) := by
  obtain ⟨σ, -, hσ, hC⟩ := C.property
  rw [derived_extremePoints hσ hC]
  exact (affineIndepOn_chain hb σ hσ).id_image

/-- The dimension of a derived cell is one less than the length of its chain. -/
theorem derived_dim {C : (K.derived b hb).Face} {σ : Finset K.Face}
    (hσ : IsChain (· ≤ ·) (σ : Set K.Face)) (hC : C.val = convexHull ℝ (b '' (σ : Set K.Face))) :
    C.dim + 1 = σ.card := by
  have hn : σ.Nonempty := by
    have h := C.nonempty
    rw [hC, convexHull_nonempty_iff, image_nonempty, Finset.coe_nonempty] at h
    exact h
  have hr := (affineIndepOn_chain hb σ hσ).finrank_vectorSpan_image σ.finite_toSet
    (Finset.coe_nonempty.mpr hn)
  rw [Set.ncard_coe_finset] at hr
  rw [Face.dim, hC, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan, hr]
  exact Nat.sub_add_cancel hn.card_pos

/-- Faces of a derived subdivision are ordered by inclusion of their chains. -/
theorem derived_le_iff {C D : (K.derived b hb).Face} {σ τ : Finset K.Face}
    (hσ : IsChain (· ≤ ·) (σ : Set K.Face)) (hC : C.val = convexHull ℝ (b '' (σ : Set K.Face)))
    (hτ : IsChain (· ≤ ·) (τ : Set K.Face)) (hD : D.val = convexHull ℝ (b '' (τ : Set K.Face))) :
    C ≤ D ↔ σ ⊆ τ := by
  constructor
  · intro h G hG
    have hv := (Face.extreme h).extremePoints_subset_extremePoints
    rw [derived_extremePoints hσ hC, derived_extremePoints hτ hD] at hv
    obtain ⟨G', hG', he⟩ := hv (mem_image_of_mem b hG)
    rw [injective_of_mem_region hb he] at hG'
    exact hG'
  · intro h
    change C.val ⊆ D.val
    rw [hC, hD]
    exact convexHull_mono (image_mono (Finset.coe_subset.mpr h))

/-- The chain of a derived cell is unique. -/
theorem derived_chain_unique {C : (K.derived b hb).Face} {σ τ : Finset K.Face}
    (hσ : IsChain (· ≤ ·) (σ : Set K.Face)) (hC : C.val = convexHull ℝ (b '' (σ : Set K.Face)))
    (hτ : IsChain (· ≤ ·) (τ : Set K.Face)) (hD : C.val = convexHull ℝ (b '' (τ : Set K.Face))) :
    σ = τ :=
  subset_antisymm ((derived_le_iff hσ hC hτ hD).mp le_rfl) ((derived_le_iff hτ hD hσ hC).mp le_rfl)

end Simplex

/-- Restricting a derived subdivision to a face gives the derived subdivision of the
restricted complex, with the same chosen points. -/
theorem derived_restrict (K : Complex V) (b : K.Face → V) (hb : ∀ F, b F ∈ F.region)
    (F : K.Face) : (K.derived b hb).restrict F.val =
      (K.restrict F.val).derived (b ∘ K.inclusion F.val) (fun G => hb (K.inclusion F.val G)) := by
  ext A
  constructor
  · rintro ⟨⟨σ, hn, hσ, rfl⟩, hsub⟩
    have hσF : ∀ G ∈ σ, G ≤ F := fun G hG =>
      Face.le_of_mem (hb G) (hsub (subset_convexHull ℝ _ (mem_image_of_mem b hG)))
    set σ' := Finset.univ.filter (fun G' => K.inclusion F.val G' ∈ σ)
    have himg : K.inclusion F.val '' (σ' : Set (K.restrict F.val).Face) = σ := by
      ext G
      constructor
      · rintro ⟨G', hG', rfl⟩
        exact (Finset.mem_filter.mp hG').2
      · intro hG
        exact ⟨⟨G.val, G.property, hσF G hG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩, rfl⟩
    refine ⟨σ', ?_, fun x hx y hy hne => ?_, by rw [image_comp, himg]⟩
    · have h : (K.inclusion F.val '' (σ' : Set (K.restrict F.val).Face)).Nonempty := by
        rw [himg]; exact Finset.coe_nonempty.mpr hn
      exact Finset.coe_nonempty.mp h.of_image
    · have hx' : K.inclusion F.val x ∈ (σ : Set K.Face) := by rw [← himg]; exact mem_image_of_mem _ hx
      have hy' : K.inclusion F.val y ∈ (σ : Set K.Face) := by rw [← himg]; exact mem_image_of_mem _ hy
      exact (hσ hx' hy' ((K.inclusion F.val).injective.ne hne)).imp
        (K.inclusion F.val).le_iff_le.mp (K.inclusion F.val).le_iff_le.mp
  · rintro ⟨σ', hn, hσ', rfl⟩
    refine ⟨⟨σ'.image (K.inclusion F.val), hn.image _, ?_, ?_⟩, ?_⟩
    · rw [Finset.coe_image]; exact hσ'.image (K.inclusion F.val)
    · rw [Finset.coe_image, image_comp]
    · refine convexHull_min ?_ F.convex
      rintro _ ⟨G, -, rfl⟩
      exact G.property.2 ((K.inclusion F.val G).region_subset (hb _))

section Barycentric

/-- The barycentre of a face lies in its relative interior. -/
theorem Face.barycentre_mem (F : K.Face) : barycentre F.val ∈ F.region := by
  have h := F.vertices_finite
  rw [barycentre, dite_eq_left_of_eq_true (eq_true h)]
  have hT : h.toFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have hv := F.hull_vertices
    rw [← h.coe_toFinset, he, Finset.coe_empty, convexHull_empty] at hv
    exact F.nonempty.ne_empty hv.symm
  have hc : (0 : ℝ) < h.toFinset.card := Nat.cast_pos.mpr hT.card_pos
  have hmem : (h.toFinset.card : ℝ)⁻¹ • ∑ v ∈ h.toFinset, v ∈ openHull id h.toFinset :=
    ⟨fun _ => (h.toFinset.card : ℝ)⁻¹, fun _ _ => inv_pos.mpr hc,
      by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne'],
      by rw [Finset.smul_sum]; rfl⟩
  have hx := openHull_subset_intrinsicInterior h.toFinset hmem
  rwa [image_id, h.coe_toFinset, F.hull_vertices] at hx

/-- The barycentric subdivision: the derived subdivision at the barycentres of the faces. -/
def barycentric (K : Complex V) : Complex V :=
  K.derived (fun F => barycentre F.val) (fun F => F.barycentre_mem)

/-- The cells of the barycentric subdivision are the convex hulls of the barycentres of the
nonempty chains of faces. -/
theorem mem_barycentric_cells {A : Set V} : A ∈ K.barycentric.cells ↔
    ∃ σ : Finset K.Face, σ.Nonempty ∧ IsChain (· ≤ ·) (σ : Set K.Face) ∧
      A = convexHull ℝ ((fun F : K.Face => barycentre F.val) '' (σ : Set K.Face)) :=
  Iff.rfl

/-- The barycentric subdivision refines the complex. -/
theorem barycentric_refines (K : Complex V) : Refines K.barycentric K :=
  K.derived_refines _ _

variable {C D : K.barycentric.Face} {σ τ : Finset K.Face}

/-- The open cell of a chain is the set of positive combinations of its barycentres. -/
theorem barycentric_region (hσ : IsChain (· ≤ ·) (σ : Set K.Face))
    (hC : C.val = convexHull ℝ ((fun F : K.Face => barycentre F.val) '' (σ : Set K.Face))) :
    C.region = openHull (fun F : K.Face => barycentre F.val) σ :=
  derived_region (K := K) hσ hC

/-- The carrier of a barycentric cell is the largest face of its chain. -/
theorem barycentric_carrier (hσ : IsChain (· ≤ ·) (σ : Set K.Face))
    (hC : C.val = convexHull ℝ ((fun F : K.Face => barycentre F.val) '' (σ : Set K.Face)))
    {F : K.Face} (hF : F ∈ σ) (hle : ∀ G ∈ σ, G ≤ F) :
    K.barycentric_refines.carrier C = F :=
  derived_carrier (K := K) hσ hC hF hle

/-- The vertices of a barycentric cell are the barycentres of its chain. -/
theorem barycentric_extremePoints (hσ : IsChain (· ≤ ·) (σ : Set K.Face))
    (hC : C.val = convexHull ℝ ((fun F : K.Face => barycentre F.val) '' (σ : Set K.Face))) :
    C.val.extremePoints ℝ = (fun F : K.Face => barycentre F.val) '' (σ : Set K.Face) :=
  derived_extremePoints (K := K) hσ hC

/-- The barycentric subdivision is a triangulation: the vertices of each cell are affinely
independent. -/
theorem barycentric_affineIndepOn (C : K.barycentric.Face) :
    AffineIndepOn ℝ id (C.val.extremePoints ℝ) :=
  derived_affineIndepOn (K := K) C

/-- The dimension of a barycentric cell is one less than the length of its chain. -/
theorem barycentric_dim (hσ : IsChain (· ≤ ·) (σ : Set K.Face))
    (hC : C.val = convexHull ℝ ((fun F : K.Face => barycentre F.val) '' (σ : Set K.Face))) :
    C.dim + 1 = σ.card :=
  derived_dim (K := K) hσ hC

/-- Barycentric cells are ordered by inclusion of their chains. -/
theorem barycentric_le_iff (hσ : IsChain (· ≤ ·) (σ : Set K.Face))
    (hC : C.val = convexHull ℝ ((fun F : K.Face => barycentre F.val) '' (σ : Set K.Face)))
    (hτ : IsChain (· ≤ ·) (τ : Set K.Face))
    (hD : D.val = convexHull ℝ ((fun F : K.Face => barycentre F.val) '' (τ : Set K.Face))) :
    C ≤ D ↔ σ ⊆ τ :=
  derived_le_iff (K := K) hσ hC hτ hD

/-- The barycentric subdivision is compatible with restriction to a face. -/
theorem barycentric_restrict (K : Complex V) (F : K.Face) :
    K.barycentric.restrict F.val = (K.restrict F.val).barycentric :=
  K.derived_restrict (fun F => barycentre F.val) (fun F => F.barycentre_mem) F

end Barycentric
end Complex
end Langlands.Topology.Polyhedral
