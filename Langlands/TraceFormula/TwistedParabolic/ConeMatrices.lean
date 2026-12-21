import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card

/-! # Products and inversion on the subsets of a finite simple system -/

noncomputable section

open scoped Classical

namespace Langlands.TraceFormula.TwistedParabolic.ConeMatrices

variable {ι : Type*} [Fintype ι]

/-- Interval product of the difference between lower and upper endpoint data. -/
def transition (r w : Set ι → ι → ℤ) : Matrix (Set ι) (Set ι) ℤ :=
  Matrix.of fun I J => if I ⊆ J then ∏ i ∈ (J \ I).toFinset, (r I i - w J i) else 0

/-- The root cutoffs depend on the lower endpoint. -/
def primal (r : Set ι → ι → ℤ) : Matrix (Set ι) (Set ι) ℤ := transition r 0

/-- The weight cutoffs depend on the upper endpoint. Each intervening index
contributes a minus sign. -/
def signedDual (w : Set ι → ι → ℤ) : Matrix (Set ι) (Set ι) ℤ := transition 0 w

variable (r w : Set ι → ι → ℤ) {I J : Set ι}

theorem transition_apply (h : I ⊆ J) :
    transition r w I J = ∏ i ∈ (J \ I).toFinset, (r I i - w J i) := ite_eq_left h

theorem transition_of_not_subset (h : ¬ I ⊆ J) : transition r w I J = 0 := ite_eq_right h

theorem transition_diag (I : Set ι) : transition r w I I = 1 := by
  simp [transition_apply r w (Set.Subset.refl I)]

theorem primal_apply (h : I ⊆ J) : primal r I J = ∏ i ∈ (J \ I).toFinset, r I i := by
  simp [primal, transition_apply _ _ h]

theorem signedDual_apply (h : I ⊆ J) : signedDual w I J =
    (-1 : ℤ) ^ Nat.card (↥(J \ I)) * ∏ i ∈ (J \ I).toFinset, w J i := by
  rw [signedDual, transition_apply _ _ h]
  simp only [Pi.zero_apply, zero_sub, Finset.prod_neg, Set.toFinset_card, Nat.card_eq_fintype_card]

theorem transition_ne_zero_iff (h : I ⊆ J) :
    transition r w I J ≠ 0 ↔ ∀ i ∈ J \ I, r I i ≠ w J i := by
  simp [transition_apply _ _ h, Finset.prod_ne_zero_iff, sub_ne_zero]

/-- Expansion by all intermediate subsets, including both endpoints. -/
theorem primal_mul_signedDual : primal r * signedDual w = transition r w := by
  ext I J
  rw [Matrix.mul_apply]
  by_cases h : I ⊆ J
  · rw [transition_apply _ _ h, ← Finset.sum_filter_of_ne
      (p := fun K : Set ι => I ⊆ K ∧ K ⊆ J) (by
        intro K _ hK
        refine ⟨Classical.byContradiction fun h' => ?_, Classical.byContradiction fun h' => ?_⟩
        · exact hK (by rw [primal, transition_of_not_subset _ _ h', zero_mul])
        · exact hK (by rw [signedDual, transition_of_not_subset _ _ h', mul_zero]))]
    simp_rw [sub_eq_add_neg]
    rw [Finset.prod_add]
    apply Finset.sum_nbij' (fun K => (K \ I).toFinset) (fun t => I ∪ (t : Set ι))
    · intro K hK
      exact Finset.mem_powerset.mpr (Set.toFinset_subset_toFinset.mpr
        (Set.sdiff_subset_sdiff (Finset.mem_filter.mp hK).2.2 Set.Subset.rfl))
    · intro t ht
      have ht' := Set.subset_toFinset.mp (Finset.mem_powerset.mp ht)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Set.subset_union_left,
        Set.union_subset h (ht'.trans Set.sdiff_subset)⟩
    · intro K hK
      rw [Set.coe_toFinset, Set.union_sdiff_cancel (Finset.mem_filter.mp hK).2.1]
    · intro t ht
      have ht' := Set.subset_toFinset.mp (Finset.mem_powerset.mp ht)
      ext i
      simp only [Set.mem_toFinset, Set.mem_sdiff, Set.mem_union, Finset.mem_coe]
      exact ⟨fun h' => h'.1.resolve_left h'.2, fun hi => ⟨Or.inr hi, (ht' hi).2⟩⟩
    · intro K hK
      obtain ⟨hIK, hKJ⟩ := (Finset.mem_filter.mp hK).2
      have he : (J \ I).toFinset \ (K \ I).toFinset = (J \ K).toFinset := by
        ext i
        simp only [Finset.mem_sdiff, Set.mem_toFinset, Set.mem_sdiff]
        exact ⟨fun h' => ⟨h'.1.1, fun hi => h'.2 ⟨hi, h'.1.2⟩⟩,
          fun h' => ⟨⟨h'.1, mt (@hIK i) h'.2⟩, fun hk => h'.2 hk.1⟩⟩
      rw [he, primal_apply _ hIK, signedDual, transition_apply _ _ hKJ]
      simp
  · rw [transition_of_not_subset _ _ h]
    apply Finset.sum_eq_zero
    intro K _
    by_cases hK : I ⊆ K
    · rw [signedDual, transition_of_not_subset _ _ (show ¬ K ⊆ J from fun h' => h (hK.trans h')),
        mul_zero]
    · rw [primal, transition_of_not_subset _ _ hK, zero_mul]

/-- On each nontrivial interval at least one pair of tests agrees. -/
def Agreement (r w : Set ι → ι → ℤ) : Prop :=
  ∀ I J, I ⊂ J → ∃ i ∈ J \ I, r I i = w J i

theorem transition_eq_one (h : Agreement r w) : transition r w = 1 := by
  ext I J
  rw [Matrix.one_apply]
  by_cases he : I = J
  · subst J
    rw [transition_diag, ite_eq_left rfl]
  rw [ite_eq_right he]
  by_cases hIJ : I ⊆ J
  · obtain ⟨i, hi, heq⟩ := h I J ⟨hIJ, fun h' => he (Set.Subset.antisymm hIJ h')⟩
    exact Classical.byContradiction fun hn => (transition_ne_zero_iff r w hIJ).mp hn i hi heq
  exact transition_of_not_subset _ _ hIJ

theorem signedDual_mul_primal (h : Agreement r w) : signedDual w * primal r = 1 := by
  rw [mul_eq_one_comm, primal_mul_signedDual, transition_eq_one _ _ h]

theorem inversion (h : Agreement r w) (w' : Set ι → ι → ℤ) :
    signedDual w * transition r w' = signedDual w' := by
  rw [← primal_mul_signedDual, ← Matrix.mul_assoc, signedDual_mul_primal _ _ h, one_mul]

theorem composition {r' w' : Set ι → ι → ℤ} (h : Agreement r' w') (w'' : Set ι → ι → ℤ) :
    transition r w' * transition r' w'' = transition r w'' := by
  rw [← primal_mul_signedDual, Matrix.mul_assoc, inversion _ _ h, primal_mul_signedDual]

end Langlands.TraceFormula.TwistedParabolic.ConeMatrices
