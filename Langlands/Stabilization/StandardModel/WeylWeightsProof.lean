import Langlands.Stabilization.StandardModel.WeylWeights
import Mathlib.Tactic.NormNum

/-! # Evaluation of the Weyl averages -/

open scoped Classical
open Langlands.Endoscopy.Tempered.MokComponents

namespace Langlands.Stabilization.StandardModel

theorem rankOneWeight_eq (a : ℤ) : rankOneWeight a = -1 / 4 := by
  norm_num [rankOneWeight, weylWeight, Finset.sum_filter, Fintype.sum_bool,
    Matrix.det_fin_one, rootSign, Matrix.neg_mulVec, Finset.filter_singleton]

private theorem diag_det {q : ℕ} (x : Fin q → ℤˣ) :
    (Matrix.diagonal (fun i => (x i : ℤ)) - 1).det =
      if ∀ i, x i = -1 then (-2 : ℤ) ^ q else 0 := by
  rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.det_diagonal]
  split
  · rename_i h
    simp [h, show (-1 : ℤ) - 1 = -2 by decide]
  · rename_i h
    obtain ⟨i, hi⟩ := not_forall.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [(Int.units_eq_one_or (x i)).resolve_right hi]

theorem torusWeight_eq {q : ℕ} (x : Fin q → ℤˣ) :
    torusWeight x = if ∀ i, x i = -1 then 1 / 2 ^ q else 0 := by
  simp only [torusWeight, weylWeight, Finset.sum_filter, diag_det]
  by_cases h : ∀ i, x i = -1 <;>
    norm_num [h, rootSign, Int.natAbs_pow, div_eq_mul_inv]

theorem doubleSigns_iff {q r : ℕ} (h : q ≤ r) (x : Case1 q r) :
    (∀ i, doubleSigns h x i = -1) ↔ x ∈ ell1 q r := by
  constructor
  · obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    intro ha
    refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    intro i hi
    exact ha ⟨i, hi⟩
  · intro hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    intro i
    exact (Finset.mem_filter.mp ha).2 (Fin.castLE h i) i.isLt

theorem unitaryWeight_eq {q r : ℕ} (h : q ≤ r) (x : Case1 q r) :
    unitaryWeight h x = if x ∈ ell1 q r then 1 / 2 ^ (q + r - tIndex q r) else 0 := by
  have ht : tIndex q r ≤ r := by unfold tIndex; split <;> omega
  rw [unitaryWeight, card_case1 h, torusWeight_eq, Nat.add_sub_assoc ht, pow_add]
  simp only [doubleSigns_iff h x]
  split <;> simp [div_eq_mul_inv, mul_comm]

theorem weylWeights : WeylWeightsStatement :=
  ⟨fun a _ => rankOneWeight_eq a, fun _ => torusWeight_eq,
   fun _ _ h x => ⟨doubleSigns_iff h x, unitaryWeight_eq h x⟩⟩

end Langlands.Stabilization.StandardModel
