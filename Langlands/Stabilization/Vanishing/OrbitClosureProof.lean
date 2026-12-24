import Langlands.Stabilization.Vanishing.OrbitClosure
import Mathlib.Data.Set.Finite.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Simultaneous closure by a finite product of translation groups -/

namespace Langlands.Stabilization.Vanishing

theorem orbitClosure {Λ T I : Type*} [CommGroup T] [Fintype I]
    (pos : Λ → T) (hinj : Function.Injective pos)
    (Q : I → Type*) [∀ i, Group (Q i)] [∀ i, Finite (Q i)]
    (shift : ∀ i, Q i →* T) (S : Finset Λ) :
    OrbitClosureStatement pos hinj Q shift S := by
  classical
  let reach : S × (∀ i, Q i) → T := fun p => pos p.1.val * ∏ i, shift i (p.2 i)
  have h : (pos ⁻¹' Set.range reach).Finite :=
    (Set.finite_range reach).preimage hinj.injOn
  have sub : S ⊆ h.toFinset := by
    intro x hx
    rw [Set.Finite.mem_toFinset]
    exact ⟨(⟨x, hx⟩, 1), by simp [reach]⟩
  refine ⟨h.toFinset, sub, ?_, ?_⟩
  · intro i x hx a y hy
    rw [Set.Finite.mem_toFinset] at hx ⊢
    obtain ⟨⟨s, q⟩, hq⟩ := hx
    refine ⟨(s, q * Pi.mulSingle i a), ?_⟩
    have single : ∏ j, shift j (Pi.mulSingle i a j) = shift i a := by
      rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i), Pi.mulSingle_eq_same]
      intro j _ hj
      rw [Pi.mulSingle_eq_of_ne hj, map_one]
    rw [hy, ← hq]
    simp only [reach, Pi.mul_apply, map_mul, Finset.prod_mul_distrib, single, mul_assoc]
  · intro f e X hf he
    rw [Finset.sum_subset sub (fun x _ hx => hf x hx)]
    simp_rw [he, Finset.mul_sum]
    exact Finset.sum_comm

end Langlands.Stabilization.Vanishing
