import Langlands.Stabilization.StandardModel.RootOrder

/-! # Reflected leading terms and the parity of the SL₂ shifts -/

noncomputable section
set_option autoImplicit false
open scoped Classical Topology
open Filter

namespace Langlands.Stabilization.StandardModel

namespace RootOrder

private theorem product_power {z : ℂ} (hz : z ≠ 0) (f : ℕ → ℤ) (s : Finset ℕ) :
    ∏ j ∈ s, z ^ f j = z ^ ∑ j ∈ s, f j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => rw [Finset.prod_insert hj, ih, Finset.sum_insert hj, zpow_add₀ hz]

private theorem shifted_leading (A : Factor) (n : ℕ) :
    Tendsto (fun z => shifted A n z / z ^ total A n) (𝓝[≠] 0) (𝓝 (coefficient A n)) := by
  have h := tendsto_finsetProd (f := fun j z => A.L ((shift n j : ℂ) / 2 + z) /
    z ^ A.order (shift n j)) (a := fun j => A.c (shift n j)) (Finset.range n)
    (fun j _ => A.leading (shift n j))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [Finset.prod_div_distrib, product_power (show z ≠ 0 from hz)]
  rfl

private theorem reflected_leading {g : ℂ → ℂ} {a : ℤ} {c : ℂ}
    (h : Tendsto (fun z : ℂ => g z / z ^ a) (𝓝[≠] 0) (𝓝 c)) :
    Tendsto (fun z : ℂ => g (-z) / z ^ a) (𝓝[≠] 0) (𝓝 ((-1 : ℂ) ^ a * c)) := by
  have hn : Tendsto (fun z : ℂ => -z) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (show Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds).neg
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact neg_ne_zero.mpr (show z ≠ 0 from hz)
  apply ((h.comp hn).const_mul ((-1 : ℂ) ^ a)).congr'
  filter_upwards with z
  change (-1 : ℂ) ^ a * (g (-z) / (-z) ^ a) = _
  rw [← mul_div_assoc, show (-z) ^ a = (-1 : ℂ) ^ a * z ^ a by rw [← mul_zpow, neg_one_mul],
    mul_div_mul_left _ _ (zpow_ne_zero _ (by simp))]

private theorem coefficient_ne_zero (A : Factor) (n : ℕ) : coefficient A n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => A.nonzero _

private theorem quotient : Quotient := by
  intro A B n h
  have he : total B n = total A n := by simp only [total, h]
  have hn := reflected_leading (shifted_leading B n)
  rw [he] at hn
  rw [← mul_div_assoc]
  apply (hn.div (shifted_leading A n) (coefficient_ne_zero A n)).congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact div_div_div_cancel_right₀ (zpow_ne_zero _ (show z ≠ 0 from hz)) _ _

private theorem centre (A : Factor) (ε : ℂ → ℂ) (h : Equation A ε) :
    (-1 : ℂ) ^ A.order 1 = ε (1 / 2) := by
  have hl : Tendsto (fun z : ℂ => A.L (1 / 2 + z) / z ^ A.order 1) (𝓝[≠] 0) (𝓝 (A.c 1)) := by
    simpa using A.leading 1
  have he : Tendsto (fun z : ℂ => ε (1 / 2 + z)) (𝓝[≠] 0) (𝓝 (ε (1 / 2))) := by
    apply h.continuous.tendsto.comp
    simpa only [add_zero] using (show Tendsto (fun z : ℂ => z) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds).const_add (1 / 2)
  have hr := reflected_leading (g := fun z => A.L (1 / 2 + z)) hl
  have heq : A.c 1 = ε (1 / 2) * ((-1 : ℂ) ^ A.order 1 * A.c 1) := by
    apply tendsto_nhds_unique hl
    apply (he.mul hr).congr'
    filter_upwards [h.reflected] with z hz
    rw [hz, mul_div_assoc]
  have hs : (-1 : ℂ) ^ A.order 1 * (-1 : ℂ) ^ A.order 1 = 1 := by
    rw [← mul_zpow, neg_mul_neg, one_mul, one_zpow]
  apply mul_right_cancel₀ (A.nonzero 1)
  calc
    _ = (-1 : ℂ) ^ A.order 1 * (ε (1 / 2) * ((-1 : ℂ) ^ A.order 1 * A.c 1)) := by rw [← heq]
    _ = ε (1 / 2) * A.c 1 := by rw [mul_left_comm, ← mul_assoc _ _ (A.c 1), hs, one_mul]

private theorem total_step (A : Factor) (n : ℕ) :
    total A (n+2) = total A n + A.order (1 - n) := by
  have he (j : ℕ) : shift (n + 2) (j + 1) = shift n j := by unfold shift; omega
  have ht : 2 < shift (n + 2) 0 := by unfold shift; omega
  have hb : shift (n + 2) (n + 1) = 1 - n := by unfold shift; omega
  unfold total
  rw [Finset.sum_range_succ, Finset.sum_range_succ', hb, A.outside _ (Or.inr ht), add_zero]
  simp_rw [he]

private theorem parity (A : Factor) (ε : ℂ → ℂ) (h : Equation A ε) (n : ℕ) :
    (-1 : ℂ) ^ total A (n+2) = if Even n then ε (1 / 2) else 1 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [total_step, ite_eq_left (Even.zero), ← centre A ε h]
    simp [total]
  | one =>
    have h1 : total A 1 = A.order 2 := by norm_num [total, shift]
    rw [total_step, h1, Nat.cast_one, sub_self, h.ends, zpow_add₀ (by simp), ← mul_zpow]
    simp
  | more n ih _ =>
    have he : Even (n+2) ↔ Even n := by rw [Nat.even_iff, Nat.even_iff]; omega
    rw [total_step A (n+2), A.outside _ (Or.inl (by omega)), add_zero, ih]
    simp only [he]

private theorem selfDual : SelfDual := by
  intro A ε h n hn
  have hq := quotient A A n rfl
  rw [div_self (coefficient_ne_zero A n), mul_one] at hq
  match n with
  | 0 => omega
  | 1 =>
    have h1 : total A 1 = A.order 2 := by norm_num [total, shift]
    simpa [h1] using hq
  | n + 2 =>
    have he : Even (n+2) ↔ Even n := by rw [Nat.even_iff, Nat.even_iff]; omega
    rw [parity A ε h n] at hq
    simp only [he, ite_eq_right (show n + 2 ≠ 1 by omega)]
    exact hq

end RootOrder

theorem rootOrder : RootOrderStatement := ⟨RootOrder.quotient, RootOrder.selfDual⟩

end Langlands.Stabilization.StandardModel
