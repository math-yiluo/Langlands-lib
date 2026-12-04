import Langlands.Topology.SemialgebraicTriangulation.BarycentricSubdivision
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-! # Proof of the barycentric subdivision statement

The barycentric subdivision of a finite abstract simplicial complex `L` has the faces of `L`
as vertices and the nonempty chains of faces of `L` as faces. The map sending the vertex
attached to a face to the barycenter of that face extends linearly to a homeomorphism of
barycentric realizations. This file proves
`Langlands.Topology.SemialgebraicTriangulation.BarycentricSubdivisionStatement` with this
construction. -/

noncomputable section

open scoped BigOperators
open Function

set_option autoImplicit false

namespace Langlands.Topology.SemialgebraicTriangulation

namespace BarycentricSubdivisionProof

open AbstractSimplicialComplex

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-! ### Facts on barycentric coordinates -/

omit [DecidableEq V] in
/-- A nonnegative vector without positive coordinates is zero. -/
theorem eq_zero_of_positiveCoordinates_eq_empty {x : V → ℝ} (hx : ∀ v, 0 ≤ x v)
    (h : positiveCoordinates x = ∅) : x = 0 := by
  funext v
  refine le_antisymm (le_of_not_gt fun hv => ?_) (hx v)
  have : v ∈ positiveCoordinates x := (mem_positiveCoordinates x v).2 hv
  rw [h] at this
  exact Finset.notMem_empty v this

omit [DecidableEq V] in
/-- A nonnegative vector with coordinate sum `1` has a positive coordinate. -/
theorem positiveCoordinates_nonempty_of_sum {x : V → ℝ} (hx : ∀ v, 0 ≤ x v)
    (hs : (∑ v, x v) = 1) : (positiveCoordinates x).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  have hz := eq_zero_of_positiveCoordinates_eq_empty hx h
  simp [hz] at hs

/-- The vertex point of `v` has support `{v}`. -/
theorem positiveCoordinates_single (v : V) :
    positiveCoordinates (Pi.single v (1 : ℝ) : V → ℝ) = {v} := by
  ext w
  rw [mem_positiveCoordinates, Finset.mem_singleton]
  by_cases h : w = v
  · subst h
    simp
  · simp [h]

/-! ### The chain complex of a family of finite sets -/

/-- A set of indices whose images under `f` are pairwise comparable under inclusion. -/
def IsInclusionChain (f : W → Finset V) (S : Finset W) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, f a ⊆ f b ∨ f b ⊆ f a

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem IsInclusionChain.mono {f : W → Finset V} {S T : Finset W} (h : IsInclusionChain f S)
    (hT : T ⊆ S) : IsInclusionChain f T :=
  fun a ha b hb => h a (hT ha) b (hT hb)

omit [Fintype V] [DecidableEq V] [Fintype W] in
/-- Adding an index whose image contains the images of all members keeps a chain. -/
theorem IsInclusionChain.insert {f : W → Finset V} {S : Finset W} (h : IsInclusionChain f S)
    {t : W} (ht : ∀ u ∈ S, f u ⊆ f t) : IsInclusionChain f (insert t S) := by
  intro a ha b hb
  rw [Finset.mem_insert] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact Or.inl subset_rfl
  · exact Or.inr (ht b hb)
  · exact Or.inl (ht a ha)
  · exact h a ha b hb

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
/-- A nonempty chain has a largest member. -/
theorem IsInclusionChain.exists_top {f : W → Finset V} {S : Finset W} (h : IsInclusionChain f S)
    (hS : S.Nonempty) : ∃ t ∈ S, ∀ u ∈ S, f u ⊆ f t := by
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image S (fun w => (f w).card) hS
  refine ⟨t, ht, fun u hu => ?_⟩
  rcases h u hu t ht with h' | h'
  · exact h'
  · exact (Finset.eq_of_subset_of_card_le h' (hmax u hu)).ge

omit [Fintype V] [Fintype W] [DecidableEq W] in
/-- The union of the images of a set with a largest member is the image of that member. -/
theorem biUnion_eq_of_top {f : W → Finset V} {S : Finset W} {t : W} (ht : t ∈ S)
    (htop : ∀ u ∈ S, f u ⊆ f t) : S.biUnion f = f t :=
  subset_antisymm (Finset.biUnion_subset.mpr htop) (Finset.subset_biUnion_of_mem f ht)

/-- The complex on `W` whose faces are the nonempty chains of `f`. -/
def chainComplex (f : W → Finset V) : AbstractSimplicialComplex W where
  faces := {S | S.Nonempty ∧ IsInclusionChain f S}
  isRelLowerSet_faces := fun _ hS => ⟨hS.1, fun _ hTS hT => ⟨hT, hS.2.mono hTS⟩⟩
  singleton_mem w := ⟨Finset.singleton_nonempty w, by
    intro a ha b hb
    rw [Finset.mem_singleton] at ha hb
    subst ha
    subst hb
    exact Or.inl subset_rfl⟩

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem mem_chainComplex {f : W → Finset V} {S : Finset W} :
    S ∈ chainComplex f ↔ S.Nonempty ∧ IsInclusionChain f S :=
  Iff.rfl

/-! ### Barycenters and the barycentric map -/

/-- The barycenter of a finite set of vertices, in barycentric coordinates. -/
def barycenter (s : Finset V) : V → ℝ :=
  fun v => if v ∈ s then ((s.card : ℝ))⁻¹ else 0

omit [Fintype V] in
theorem barycenter_nonneg (s : Finset V) (v : V) : 0 ≤ barycenter s v := by
  unfold barycenter
  split_ifs <;> positivity

omit [Fintype V] in
theorem barycenter_of_mem {s : Finset V} {v : V} (hv : v ∈ s) :
    barycenter s v = ((s.card : ℝ))⁻¹ := by
  simp [barycenter, hv]

omit [Fintype V] in
theorem barycenter_of_notMem {s : Finset V} {v : V} (hv : v ∉ s) : barycenter s v = 0 := by
  simp [barycenter, hv]

omit [Fintype V] in
theorem barycenter_pos_iff {s : Finset V} {v : V} : 0 < barycenter s v ↔ v ∈ s := by
  by_cases h : v ∈ s
  · rw [barycenter_of_mem h]
    simp only [h, iff_true]
    exact inv_pos.mpr (by exact_mod_cast Finset.card_pos.mpr ⟨v, h⟩)
  · simp [barycenter_of_notMem h, h]

theorem sum_barycenter {s : Finset V} (hs : s.Nonempty) : (∑ v, barycenter s v) = 1 := by
  have hcard : (s.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hs).ne'
  unfold barycenter
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  exact mul_inv_cancel₀ hcard

/-- The linear map sending the coordinate vector of `w` to the barycenter of `f w`. -/
def barycentricMap (f : W → Finset V) : (W → ℝ) →ₗ[ℝ] (V → ℝ) :=
  Fintype.linearCombination ℝ fun w => barycenter (f w)

omit [Fintype V] [DecidableEq W] in
theorem barycentricMap_apply (f : W → Finset V) (μ : W → ℝ) (v : V) :
    barycentricMap f μ v = ∑ w, μ w * barycenter (f w) v := by
  simp [barycentricMap, Fintype.linearCombination_apply, Finset.sum_apply]

omit [Fintype V] in
theorem barycentricMap_single (f : W → Finset V) (w : W) (r : ℝ) :
    barycentricMap f (Pi.single w r) = r • barycenter (f w) := by
  simp [barycentricMap]

omit [Fintype V] [DecidableEq W] in
theorem continuous_barycentricMap (f : W → Finset V) : Continuous (barycentricMap f) :=
  LinearMap.continuous_of_finiteDimensional _

omit [Fintype V] [DecidableEq W] in
theorem barycentricMap_nonneg (f : W → Finset V) {μ : W → ℝ} (hμ : ∀ w, 0 ≤ μ w) (v : V) :
    0 ≤ barycentricMap f μ v := by
  rw [barycentricMap_apply]
  exact Finset.sum_nonneg fun w _ => mul_nonneg (hμ w) (barycenter_nonneg _ _)

omit [DecidableEq W] in
/-- When every `f w` is nonempty, the barycentric map preserves coordinate sums. -/
theorem sum_barycentricMap {f : W → Finset V} (hf : ∀ w, (f w).Nonempty) (μ : W → ℝ) :
    (∑ v, barycentricMap f μ v) = ∑ w, μ w := by
  simp_rw [barycentricMap_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.mul_sum, sum_barycenter (hf w), mul_one]

omit [DecidableEq W] in
/-- The support of the image of a nonnegative vector is the union of the sets `f w` over
the support of the vector. -/
theorem positiveCoordinates_barycentricMap (f : W → Finset V) {μ : W → ℝ}
    (hμ : ∀ w, 0 ≤ μ w) :
    positiveCoordinates (barycentricMap f μ) = (positiveCoordinates μ).biUnion f := by
  ext v
  rw [mem_positiveCoordinates, barycentricMap_apply, Finset.mem_biUnion,
    Finset.sum_pos_iff_of_nonneg (fun w _ => mul_nonneg (hμ w) (barycenter_nonneg _ _))]
  simp only [Finset.mem_univ, true_and, mem_positiveCoordinates]
  constructor
  · rintro ⟨w, hw⟩
    have h1 : 0 < μ w := by
      rcases (hμ w).eq_or_lt with h | h
      · rw [← h, zero_mul] at hw
        exact absurd hw (lt_irrefl 0)
      · exact h
    exact ⟨w, h1, barycenter_pos_iff.mp (pos_of_mul_pos_right hw (hμ w))⟩
  · rintro ⟨w, h1, h2⟩
    exact ⟨w, mul_pos h1 (barycenter_pos_iff.mpr h2)⟩

/-! ### Injectivity on chains -/

omit [Fintype V] [DecidableEq V] [DecidableEq W] in
theorem eq_zero_of_notMem_positiveCoordinates {μ : W → ℝ} (hμ : ∀ w, 0 ≤ μ w) {w : W}
    (hw : w ∉ positiveCoordinates μ) : μ w = 0 :=
  le_antisymm (le_of_not_gt fun h => hw ((mem_positiveCoordinates μ w).2 h)) (hμ w)

omit [Fintype V] [DecidableEq V] [Fintype W] in
/-- The largest member `t` of a chain `S` has a vertex in no other member of `S`. -/
theorem exists_private_vertex {f : W → Finset V} (hf : Injective f)
    (hne : ∀ w, (f w).Nonempty) {S : Finset W} (hS : IsInclusionChain f S) {t : W}
    (htop : ∀ u ∈ S, f u ⊆ f t) : ∃ v ∈ f t, ∀ u ∈ S, u ≠ t → v ∉ f u := by
  rcases (S.erase t).eq_empty_or_nonempty with h | h
  · obtain ⟨v, hv⟩ := hne t
    refine ⟨v, hv, fun u hu hut => ?_⟩
    have : u ∈ S.erase t := Finset.mem_erase.mpr ⟨hut, hu⟩
    rw [h] at this
    exact absurd this (Finset.notMem_empty u)
  · obtain ⟨t', ht', htop'⟩ := (hS.mono (Finset.erase_subset t S)).exists_top h
    have ht't : t' ≠ t := (Finset.mem_erase.mp ht').1
    have hsub : f t' ⊆ f t := htop t' (Finset.mem_erase.mp ht').2
    have hne' : f t' ≠ f t := fun heq => ht't (hf heq)
    obtain ⟨v, hv, hv'⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne'⟩)
    refine ⟨v, hv, fun u hu hut hvu => hv' ?_⟩
    exact htop' u (Finset.mem_erase.mpr ⟨hut, hu⟩) hvu

omit [Fintype V] [DecidableEq W] in
/-- On `f t`, the image of `μ` is at least the contribution `μ t / #(f t)` of `t`. -/
theorem coeff_le_barycentricMap (f : W → Finset V) {μ : W → ℝ} (hμ : ∀ w, 0 ≤ μ w) (t : W)
    {v : V} (hv : v ∈ f t) : μ t * ((f t).card : ℝ)⁻¹ ≤ barycentricMap f μ v := by
  rw [barycentricMap_apply, ← barycenter_of_mem hv]
  exact Finset.single_le_sum (f := fun w => μ w * barycenter (f w) v)
    (fun w _ => mul_nonneg (hμ w) (barycenter_nonneg _ _)) (Finset.mem_univ t)

omit [Fintype V] in
/-- For a nonnegative vector whose support is a chain with largest member `t`, the image
takes the value `μ t / #(f t)` at some vertex of `f t`. -/
theorem exists_barycentricMap_eq_coeff {f : W → Finset V} (hf : Injective f)
    (hne : ∀ w, (f w).Nonempty) {μ : W → ℝ} (hμ : ∀ w, 0 ≤ μ w)
    (hS : IsInclusionChain f (positiveCoordinates μ)) {t : W}
    (htop : ∀ u ∈ positiveCoordinates μ, f u ⊆ f t) :
    ∃ v ∈ f t, barycentricMap f μ v = μ t * ((f t).card : ℝ)⁻¹ := by
  obtain ⟨v, hv, hpriv⟩ := exists_private_vertex hf hne hS htop
  refine ⟨v, hv, ?_⟩
  rw [barycentricMap_apply, ← barycenter_of_mem hv]
  refine Finset.sum_eq_single t (fun u _ hut => ?_) (fun h => absurd (Finset.mem_univ t) h)
  by_cases hu : u ∈ positiveCoordinates μ
  · rw [barycenter_of_notMem (hpriv u hu hut), mul_zero]
  · rw [eq_zero_of_notMem_positiveCoordinates hμ hu, zero_mul]

omit [Fintype W] in
theorem update_zero_eq_sub (μ : W → ℝ) (t : W) :
    Function.update μ t 0 = μ - Pi.single t (μ t) := by
  funext w
  by_cases h : w = t
  · subst h
    simp
  · simp [h]

theorem positiveCoordinates_update_zero (μ : W → ℝ) (t : W) :
    positiveCoordinates (Function.update μ t 0) = (positiveCoordinates μ).erase t := by
  ext w
  rw [Finset.mem_erase, mem_positiveCoordinates, mem_positiveCoordinates]
  by_cases h : w = t
  · subst h
    simp
  · simp [h]

/-- On nonnegative vectors whose supports are chains, the barycentric map is injective. -/
theorem barycentricMap_injective_aux {f : W → Finset V} (hf : Injective f)
    (hne : ∀ w, (f w).Nonempty) :
    ∀ n : ℕ, ∀ μ ν : W → ℝ, (positiveCoordinates μ).card = n → (∀ w, 0 ≤ μ w) →
      (∀ w, 0 ≤ ν w) → IsInclusionChain f (positiveCoordinates μ) →
      IsInclusionChain f (positiveCoordinates ν) → barycentricMap f μ = barycentricMap f ν →
      μ = ν := by
  intro n
  induction n with
  | zero =>
    intro μ ν hn hμ hν _ _ heq
    have hμ0 : μ = 0 :=
      eq_zero_of_positiveCoordinates_eq_empty hμ (Finset.card_eq_zero.mp hn)
    have hsupp := positiveCoordinates_barycentricMap f hν
    rw [← heq, hμ0, map_zero] at hsupp
    have hempty : positiveCoordinates (0 : V → ℝ) = ∅ := by
      ext v
      simp
    rw [hempty] at hsupp
    have hν0 : positiveCoordinates ν = ∅ := by
      rw [← Finset.not_nonempty_iff_eq_empty]
      intro hνne
      have h' := hνne.biUnion fun w _ => hne w
      rw [← hsupp] at h'
      exact Finset.not_nonempty_empty h'
    rw [hμ0, eq_zero_of_positiveCoordinates_eq_empty hν hν0]
  | succ n ih =>
    intro μ ν hn hμ hν hcμ hcν heq
    have hSne : (positiveCoordinates μ).Nonempty := by
      rw [← Finset.card_pos, hn]
      exact Nat.succ_pos n
    obtain ⟨t, ht, htop⟩ := hcμ.exists_top hSne
    -- the support of the common image is `f t`
    have hsuppμ : positiveCoordinates (barycentricMap f μ) = f t := by
      rw [positiveCoordinates_barycentricMap f hμ, biUnion_eq_of_top ht htop]
    have hTne : (positiveCoordinates ν).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hT
      have := positiveCoordinates_barycentricMap f hν
      rw [← heq, hsuppμ, hT, Finset.biUnion_empty] at this
      exact (hne t).ne_empty this
    obtain ⟨t', ht', htop'⟩ := hcν.exists_top hTne
    have htt' : t' = t := by
      apply hf
      have := positiveCoordinates_barycentricMap f hν
      rw [← heq, hsuppμ, biUnion_eq_of_top ht' htop'] at this
      exact this.symm
    subst htt'
    -- the top coefficients agree
    have hcoeff : μ t' = ν t' := by
      have hcard : (0 : ℝ) < ((f t').card : ℝ)⁻¹ :=
        inv_pos.mpr (by exact_mod_cast Finset.card_pos.mpr (hne t'))
      obtain ⟨v₁, hv₁, h₁⟩ := exists_barycentricMap_eq_coeff hf hne hμ hcμ htop
      obtain ⟨v₂, hv₂, h₂⟩ := exists_barycentricMap_eq_coeff hf hne hν hcν htop'
      have l₁ := coeff_le_barycentricMap f hν t' hv₁
      have l₂ := coeff_le_barycentricMap f hμ t' hv₂
      rw [← heq, h₁] at l₁
      rw [heq, h₂] at l₂
      exact le_antisymm ((mul_le_mul_iff_left₀ hcard).mp l₂)
        ((mul_le_mul_iff_left₀ hcard).mp l₁)
    -- remove the top vertex and apply induction
    have hμ' : ∀ w, 0 ≤ Function.update μ t' 0 w := by
      intro w
      by_cases h : w = t'
      · subst h; simp
      · rw [Function.update_of_ne h]; exact hμ w
    have hν' : ∀ w, 0 ≤ Function.update ν t' 0 w := by
      intro w
      by_cases h : w = t'
      · subst h; simp
      · rw [Function.update_of_ne h]; exact hν w
    have key := ih (Function.update μ t' 0) (Function.update ν t' 0)
      (by rw [positiveCoordinates_update_zero, Finset.card_erase_of_mem ht, hn]; rfl)
      hμ' hν'
      (by rw [positiveCoordinates_update_zero]; exact hcμ.mono (Finset.erase_subset _ _))
      (by rw [positiveCoordinates_update_zero]; exact hcν.mono (Finset.erase_subset _ _))
      (by rw [update_zero_eq_sub, update_zero_eq_sub, map_sub, map_sub, heq, hcoeff])
    funext w
    by_cases h : w = t'
    · subst h; exact hcoeff
    · have := congrFun key w
      rwa [Function.update_of_ne h, Function.update_of_ne h] at this

/-! ### Surjectivity onto points with face support -/

/-- Every nonnegative vector whose support is empty or a face of `L` is the image of a
nonnegative vector whose support is a chain of faces contained in that support. -/
theorem exists_barycentricMap_eq_aux (L : AbstractSimplicialComplex V) {f : W → Finset V}
    (hsurj : ∀ s ∈ L, ∃ w, f w = s) :
    ∀ n : ℕ, ∀ y : V → ℝ, (positiveCoordinates y).card ≤ n → (∀ v, 0 ≤ y v) →
      (positiveCoordinates y = ∅ ∨ positiveCoordinates y ∈ L) →
      ∃ μ : W → ℝ, (∀ w, 0 ≤ μ w) ∧ IsInclusionChain f (positiveCoordinates μ) ∧
        (∀ w ∈ positiveCoordinates μ, f w ⊆ positiveCoordinates y) ∧
        barycentricMap f μ = y := by
  intro n
  induction n with
  | zero =>
    intro y hn hy _
    have hy0 : y = 0 :=
      eq_zero_of_positiveCoordinates_eq_empty hy (Finset.card_eq_zero.mp (Nat.le_zero.mp hn))
    refine ⟨0, fun _ => le_rfl, ?_, ?_, by rw [map_zero, hy0]⟩
    · intro a ha
      simp at ha
    · intro w hw
      simp at hw
  | succ n ih =>
    intro y hn hy hface
    rcases hface with hempty | hA
    · have hy0 : y = 0 := eq_zero_of_positiveCoordinates_eq_empty hy hempty
      refine ⟨0, fun _ => le_rfl, ?_, ?_, by rw [map_zero, hy0]⟩
      · intro a ha
        simp at ha
      · intro w hw
        simp at hw
    set A := positiveCoordinates y with hAdef
    have hAne : A.Nonempty := (L.isRelLowerSet_faces hA).1
    set c := A.inf' hAne y with hcdef
    have hcpos : 0 < c := by
      rw [hcdef, Finset.lt_inf'_iff]
      intro v hv
      exact (mem_positiveCoordinates y v).1 hv
    have hcle : ∀ v ∈ A, c ≤ y v := fun v hv => Finset.inf'_le y hv
    obtain ⟨v₀, hv₀, hv₀c⟩ := Finset.exists_mem_eq_inf' hAne y
    obtain ⟨t, ht⟩ := hsurj A hA
    have hAcard : (A.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hAne).ne'
    set k : ℝ := c * A.card with hkdef
    have hkpos : 0 < k := mul_pos hcpos (by exact_mod_cast Finset.card_pos.mpr hAne)
    set y' : V → ℝ := y - k • barycenter A with hy'def
    have hy'apply : ∀ v, y' v = if v ∈ A then y v - c else 0 := by
      intro v
      by_cases hv : v ∈ A
      · simp only [hv, ↓reduceIte, hy'def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          barycenter_of_mem hv, hkdef]
        rw [mul_assoc, mul_inv_cancel₀ hAcard, mul_one]
      · simp only [hv, ↓reduceIte, hy'def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          barycenter_of_notMem hv, mul_zero, sub_zero]
        exact eq_zero_of_notMem_positiveCoordinates hy hv
    have hy'nonneg : ∀ v, 0 ≤ y' v := by
      intro v
      rw [hy'apply]
      split_ifs with hv
      · exact sub_nonneg.mpr (hcle v hv)
      · exact le_rfl
    have hy'sub : positiveCoordinates y' ⊆ A.erase v₀ := by
      intro v hv
      rw [mem_positiveCoordinates, hy'apply] at hv
      split_ifs at hv with hvA
      · refine Finset.mem_erase.mpr ⟨?_, hvA⟩
        rintro rfl
        rw [← hv₀c, sub_self] at hv
        exact lt_irrefl 0 hv
      · exact absurd hv (lt_irrefl 0)
    have hy'subA : positiveCoordinates y' ⊆ A := hy'sub.trans (Finset.erase_subset _ _)
    have hy'card : (positiveCoordinates y').card ≤ n := by
      have h1 := Finset.card_le_card hy'sub
      rw [Finset.card_erase_of_mem hv₀] at h1
      omega
    have hy'face : positiveCoordinates y' = ∅ ∨ positiveCoordinates y' ∈ L := by
      rcases (positiveCoordinates y').eq_empty_or_nonempty with h | h
      · exact Or.inl h
      · exact Or.inr (L.isRelLowerSet_faces.mem_of_le hA hy'subA h)
    obtain ⟨μ', hμ'nonneg, hμ'chain, hμ'sub, hμ'eq⟩ := ih y' hy'card hy'nonneg hy'face
    refine ⟨μ' + Pi.single t k, ?_, ?_, ?_, ?_⟩
    · intro w
      by_cases h : w = t
      · subst h
        simp only [Pi.add_apply, Pi.single_eq_same]
        exact add_nonneg (hμ'nonneg _) hkpos.le
      · rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
        exact hμ'nonneg w
    · have hsupp : positiveCoordinates (μ' + Pi.single t k) =
          insert t (positiveCoordinates μ') := by
        ext w
        rw [Finset.mem_insert, mem_positiveCoordinates, mem_positiveCoordinates]
        by_cases h : w = t
        · subst h
          simp only [Pi.add_apply, Pi.single_eq_same, true_or, iff_true]
          exact add_pos_of_nonneg_of_pos (hμ'nonneg _) hkpos
        · simp [h]
      rw [hsupp]
      refine hμ'chain.insert fun u hu => ?_
      rw [ht]
      exact (hμ'sub u hu).trans hy'subA
    · intro w hw
      rw [mem_positiveCoordinates] at hw
      by_cases h : w = t
      · subst h
        rw [ht]
      · rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero] at hw
        exact (hμ'sub w ((mem_positiveCoordinates μ' w).2 hw)).trans hy'subA
    · rw [map_add, hμ'eq, barycentricMap_single, ht, hy'def, sub_add_cancel]

/-! ### Compactness of realizations -/

omit [DecidableEq W] in
/-- The realization is the set of points of the standard simplex lying in the coordinate
subspace of some face. -/
theorem realizationSet_eq (K : AbstractSimplicialComplex W) :
    realizationSet K = {x : W → ℝ | (∀ w, 0 ≤ x w) ∧ (∑ w, x w) = 1} ∩
      ⋃ s ∈ K.faces, {x : W → ℝ | ∀ w, w ∉ s → x w = 0} := by
  ext x
  simp only [realizationSet, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion,
    exists_prop]
  constructor
  · rintro ⟨hx, hs, hface⟩
    exact ⟨⟨hx, hs⟩, positiveCoordinates x, hface, fun w hw =>
      eq_zero_of_notMem_positiveCoordinates hx hw⟩
  · rintro ⟨⟨hx, hs⟩, s, hsK, hzero⟩
    refine ⟨hx, hs, K.isRelLowerSet_faces.mem_of_le hsK ?_
      (positiveCoordinates_nonempty_of_sum hx hs)⟩
    intro w hw
    by_contra hws
    have := hzero w hws
    rw [mem_positiveCoordinates, this] at hw
    exact lt_irrefl 0 hw

omit [DecidableEq W] in
/-- The realization of a finite complex is compact. -/
theorem isCompact_realizationSet (K : AbstractSimplicialComplex W) :
    IsCompact (realizationSet K) := by
  have hclosed : IsClosed (realizationSet K) := by
    rw [realizationSet_eq]
    refine IsClosed.inter ?_ ?_
    · have : {x : W → ℝ | (∀ w, 0 ≤ x w) ∧ (∑ w, x w) = 1} =
          (⋂ w, {x : W → ℝ | 0 ≤ x w}) ∩ {x | (∑ w, x w) = 1} := by
        ext x
        simp
      rw [this]
      exact IsClosed.inter (isClosed_iInter fun w => isClosed_le continuous_const
        (continuous_apply w)) (isClosed_eq (by fun_prop) continuous_const)
    · refine (Set.toFinite K.faces).isClosed_biUnion fun s _ => ?_
      have : {x : W → ℝ | ∀ w, w ∉ s → x w = 0} = ⋂ w, ⋂ (_ : w ∉ s), {x | x w = 0} := by
        ext x
        simp
      rw [this]
      exact isClosed_iInter fun w => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply w) continuous_const
  refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : W → ℝ)) (b := 1)) hclosed ?_
  rintro x ⟨hx, hs, _⟩
  refine ⟨fun w => hx w, fun w => ?_⟩
  change x w ≤ 1
  rw [← hs]
  exact Finset.single_le_sum (f := x) (fun w _ => hx w) (Finset.mem_univ w)

/-! ### The homeomorphism -/

variable (L : AbstractSimplicialComplex V) (f : W → Finset V)

omit [DecidableEq W] in
/-- The barycentric map sends the realization of the chain complex into that of `L`. -/
theorem barycentricMap_mem_realizationSet (hmem : ∀ w, f w ∈ L) {μ : W → ℝ}
    (hμ : μ ∈ realizationSet (chainComplex f)) : barycentricMap f μ ∈ realizationSet L := by
  obtain ⟨hμ0, hμs, hμface⟩ := hμ
  have hne : ∀ w, (f w).Nonempty := fun w => (L.isRelLowerSet_faces (hmem w)).1
  refine ⟨barycentricMap_nonneg f hμ0, by rw [sum_barycentricMap hne, hμs], ?_⟩
  obtain ⟨t, ht, htop⟩ := hμface.2.exists_top hμface.1
  rw [positiveCoordinates_barycentricMap f hμ0, biUnion_eq_of_top ht htop]
  exact hmem t

/-- The barycentric map between realizations. -/
def realizationMap (hmem : ∀ w, f w ∈ L) :
    (chainComplex f).FiniteRealization → L.FiniteRealization :=
  fun x => ⟨barycentricMap f x.1, barycentricMap_mem_realizationSet L f hmem x.2⟩

omit [DecidableEq W] in
theorem continuous_realizationMap (hmem : ∀ w, f w ∈ L) :
    Continuous (realizationMap L f hmem) :=
  ((continuous_barycentricMap f).comp continuous_subtype_val).subtype_mk _

/-- When `f` is a bijection onto the faces of `L`, the barycentric map of realizations is
bijective. -/
theorem bijective_realizationMap (hmem : ∀ w, f w ∈ L) (hf : Injective f)
    (hsurj : ∀ s ∈ L, ∃ w, f w = s) : Bijective (realizationMap L f hmem) := by
  have hne : ∀ w, (f w).Nonempty := fun w => (L.isRelLowerSet_faces (hmem w)).1
  constructor
  · intro x y hxy
    apply Subtype.ext
    exact barycentricMap_injective_aux hf hne _ x.1 y.1 rfl x.2.1 y.2.1 x.2.2.2.2 y.2.2.2.2
      (congrArg Subtype.val hxy)
  · intro y
    obtain ⟨μ, hμ0, hμchain, -, hμeq⟩ :=
      exists_barycentricMap_eq_aux L hsurj _ y.1 le_rfl y.2.1 (Or.inr y.2.2.2)
    have hμsum : (∑ w, μ w) = 1 := by
      rw [← sum_barycentricMap hne, hμeq]
      exact y.2.2.1
    have hμne : (positiveCoordinates μ).Nonempty :=
      positiveCoordinates_nonempty_of_sum hμ0 hμsum
    exact ⟨⟨μ, hμ0, hμsum, hμne, hμchain⟩, Subtype.ext hμeq⟩

/-- The barycentric map is a homeomorphism of realizations. -/
def realizationHomeomorph (hmem : ∀ w, f w ∈ L) (hf : Injective f)
    (hsurj : ∀ s ∈ L, ∃ w, f w = s) :
    (chainComplex f).FiniteRealization ≃ₜ L.FiniteRealization :=
  haveI : CompactSpace (chainComplex f).FiniteRealization :=
    isCompact_iff_compactSpace.mp (isCompact_realizationSet _)
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (bijective_realizationMap L f hmem hf hsurj))
    (continuous_realizationMap L f hmem)

theorem realizationHomeomorph_apply (hmem : ∀ w, f w ∈ L) (hf : Injective f)
    (hsurj : ∀ s ∈ L, ∃ w, f w = s) (x : (chainComplex f).FiniteRealization) :
    (realizationHomeomorph L f hmem hf hsurj x).1 = barycentricMap f x.1 :=
  rfl

end BarycentricSubdivisionProof

open BarycentricSubdivisionProof

/-- Every finite abstract simplicial complex on a finite ordinal has a barycentric
subdivision with the properties of `BarycentricSubdivisionStatement`. -/
theorem barycentricSubdivision : BarycentricSubdivisionStatement := by
  classical
  intro m L
  let F : Finset (Finset (Fin m)) := Finset.univ.filter (· ∈ L)
  let f : Fin F.card → Finset (Fin m) := fun i => (F.equivFin.symm i).1
  have hmem : ∀ i, f i ∈ L := fun i => (Finset.mem_filter.mp (F.equivFin.symm i).2).2
  have hf : Injective f := Subtype.val_injective.comp F.equivFin.symm.injective
  have hsurj : ∀ s ∈ L, ∃ i, f i = s := by
    intro s hs
    refine ⟨F.equivFin ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩⟩, ?_⟩
    simp [f]
  refine ⟨F.card, chainComplex f, realizationHomeomorph L f hmem hf hsurj, ?_⟩
  intro σ hσ
  obtain ⟨t, ht, htop⟩ := hσ.2.exists_top hσ.1
  refine ⟨f t, ?_, t, ht, ?_⟩
  · intro x hx
    rw [realizationHomeomorph_apply, positiveCoordinates_barycentricMap f x.2.1, hx,
      biUnion_eq_of_top ht htop]
  · intro x hx
    rw [realizationHomeomorph_apply, positiveCoordinates_barycentricMap f x.2.1, hx,
      positiveCoordinates_single, Finset.singleton_biUnion]

end Langlands.Topology.SemialgebraicTriangulation
