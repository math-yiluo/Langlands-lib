import Langlands.TraceFormula.Local.ConstantTerm.FieldCompactRing
import Mathlib.Data.Nat.Log

noncomputable section

open Filter Set Topology
open scoped NNReal

namespace Langlands.TraceFormula.Local.ConstantTerm.GLTwo

universe u

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F]
  [LocallyCompactSpace F]

private theorem digit_bound {C A : ℝ≥0}
    (hC : ∀ x y : F, scale (x + y) ≤ C * max (scale x) (scale y))
    {b : ℕ} (hb : 1 < b) (hb' : C ≤ scale (b : F))
    (hA : ∀ i : ℕ, i ≤ b → scale (i : F) ≤ A) (k m : ℕ) (hm : m < b ^ k) :
    scale (m : F) ≤ A * scale (b : F) ^ k := by
  induction k generalizing m with
  | zero =>
    have : m = 0 := by simpa using hm
    simp [this]
  | succ k ih =>
    have hp : 0 < b ^ k := pow_pos (by omega) _
    have hq : m / b ^ k < b := (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [pow_succ'] at hm)
    have h := hC ((m % b ^ k : ℕ) : F) (((b ^ k : ℕ) : F) * ((m / b ^ k : ℕ) : F))
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, Nat.cast_mul, Nat.cast_pow,
      map_mul, map_pow] at h
    refine h.trans ?_
    rw [pow_succ', mul_left_comm A]
    exact mul_le_mul hb' (max_le (ih _ (Nat.mod_lt m hp))
      (by rw [mul_comm]; gcongr; exact hA _ hq.le)) (by positivity) (by positivity)

private theorem compare_power {C A B : ℝ≥0}
    (hC : ∀ x y : F, scale (x + y) ≤ C * max (scale x) (scale y))
    {b : ℕ} (hb : 1 < b) (hv : 1 < scale (b : F)) (hb' : C ≤ scale (b : F))
    (hA : ∀ i : ℕ, i ≤ b → scale (i : F) ≤ A)
    {L : ℕ} (hL : C * A < scale (b : F) ^ L)
    (hB : ∀ i : ℕ, i ≤ b ^ (L + 1) → scale (i : F) ≤ B)
    {k n : ℕ} (hn : b ^ k ≤ n) (hn' : n < b ^ (k + 1)) :
    scale (b : F) ^ (k + 1) ≤ C * B * scale (n : F) := by
  let p := b ^ (k + 1 + L)
  have hn0 : 0 < n := lt_of_lt_of_le (pow_pos (by omega) _) hn
  have hq : p / n ≤ b ^ (L + 1) := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hn0]
    have he : p = b ^ (L + 1) * b ^ k := by rw [← pow_add, show L + 1 + k = k + 1 + L by omega]
    rw [he]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hn) (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hn0)
  have hr := digit_bound hC hb hb' hA (k + 1) (p % n) ((Nat.mod_lt p hn0).trans hn')
  have hr' : C * scale ((p % n : ℕ) : F) < scale (p : F) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hr (by positivity)) ?_
    unfold p
    rw [Nat.cast_pow, map_pow, pow_add _ (k + 1) L, ← mul_assoc, mul_comm (C * A)]
    exact mul_lt_mul_of_pos_left hL (pow_pos (zero_lt_one.trans hv) _)
  have h := hC ((p % n : ℕ) : F) ((n : F) * ((p / n : ℕ) : F))
  rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div, Nat.cast_mul, map_mul, mul_max_of_nonneg _ _
    (show 0 ≤ C by positivity)] at h
  have hu := (le_max_iff.mp h).resolve_left (not_le.mpr hr')
  calc
    _ ≤ scale (p : F) := by
      unfold p
      rw [Nat.cast_pow, map_pow]
      exact pow_le_pow_right₀ hv.le (Nat.le_add_right _ _)
    _ ≤ _ := hu.trans (by rw [mul_comm (scale (n : F)), mul_assoc C B]; gcongr; exact hB _ hq)

section

variable [T2Space F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

private theorem finite_bound (F : Type u) [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F]
    [T2Space F] [LocallyCompactSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (b : ℕ) : ∃ A : ℝ≥0, ∀ i : ℕ, i ≤ b → scale (i : F) ≤ A := by
  obtain ⟨A, hA⟩ := scale_bounded (((Set.finite_Iic b).image (fun i : ℕ => (i : F))).isCompact)
  exact ⟨A, fun i hi => hA _ ⟨i, hi, rfl⟩⟩

theorem scale_nat_compare (hnd : ¬ DiscreteTopology F)
    (hu : ∀ D : ℝ≥0, ∃ n : ℕ, D < scale (n : F)) :
    ∃ D : ℝ≥0, ∀ m n : ℕ, m ≤ n → scale (m : F) ≤ D * scale (n : F) := by
  obtain ⟨C, h1, hc⟩ := scale_add_bound hnd
  obtain ⟨b, hv⟩ := hu C
  have hv' := h1.trans_lt hv
  have hb : 1 < b := by
    by_contra! h
    interval_cases b <;> simp_all
  obtain ⟨A, hA⟩ := finite_bound F b
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (C * A) hv'
  obtain ⟨B, hB⟩ := finite_bound F (b ^ (L + 1))
  refine ⟨A * (C * B), fun m n hmn => ?_⟩
  by_cases hn : n = 0
  · have : m = 0 := by omega
    simp [this]
  have hk := Nat.lt_pow_succ_log_self hb n
  rw [mul_assoc A]
  exact (digit_bound hc hb hv.le hA _ _ (hmn.trans_lt hk)).trans
    (mul_le_mul_of_nonneg_left (compare_power hc hb hv' hv.le hA hL hB
      (Nat.pow_log_le_self b hn) hk) (by positivity))

end

theorem charZero_of_compare {D : ℝ≥0}
    (hD : ∀ m n : ℕ, m ≤ n → scale (m : F) ≤ D * scale (n : F)) : CharZero F := by
  apply charZero_of_inj_zero
  intro n hn
  by_contra h
  have := hD 1 n (Nat.one_le_iff_ne_zero.mpr h)
  simp [hn] at this

theorem scale_rat_bound [CharZero F] {D : ℝ≥0}
    (hD : ∀ m n : ℕ, m ≤ n → scale (m : F) ≤ D * scale (n : F))
    (q : ℚ) (hq : |q| ≤ 1) : scale (q : F) ≤ D := by
  have hp : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have he : (q.num.natAbs : ℚ) ≤ q.den := by
    rw [← Rat.num_div_den q, abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul] at hq
    simpa using hq
  have hm : q.num.natAbs ≤ q.den := by exact_mod_cast he
  have he' : scale (q.num : F) = scale (q.num.natAbs : F) := by
    cases q.num with
    | ofNat n => simp
    | negSucc n => rw [Int.cast_negSucc, scale_neg]; simp
  rw [Rat.cast_def, map_div₀, div_le_iff₀, he']
  · exact hD _ _ hm
  · exact pos_iff_ne_zero.mpr ((map_ne_zero (scale (F := F))).mpr (Nat.cast_ne_zero.mpr q.den_ne_zero))

end Langlands.TraceFormula.Local.ConstantTerm.GLTwo
