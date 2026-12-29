import Langlands.TraceFormula.Local.ConstantTerm.FieldScaling
import Langlands.TraceFormula.Local.ConstantTerm.GLTwoChart

noncomputable section

open MeasureTheory Filter Set Topology
open scoped NNReal

namespace Langlands.TraceFormula.Local.ConstantTerm.GLTwo

universe u

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalDivisionRing F]
  [LocallyCompactSpace F]

lemma scale_neg (x : F) : scale (-x) = scale x := by
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : (2 : ℕ) ≠ 0)).mp
  rw [← map_pow, ← map_pow, neg_sq]

private theorem scale_sum_le {C : ℝ≥0} (hC : ∀ x y : F, scale (x + y) ≤ C * max (scale x) (scale y))
    (D : ℝ≥0) (k : ℕ) (f : ℕ → F) (hf : ∀ i, scale (f i) ≤ D) :
    scale (∑ i ∈ Finset.range (2 ^ k), f i) ≤ C ^ k * D := by
  induction k generalizing f with
  | zero => simpa using hf 0
  | succ k ih =>
    rw [pow_succ, mul_two, Finset.sum_range_add, pow_succ', mul_assoc]
    exact (hC _ _).trans (mul_le_mul_of_nonneg_left
      (max_le (ih f hf) (ih _ (fun i => hf (2 ^ k + i)))) (by positivity))

private lemma large_two_pow (r : ℕ) : ∃ k : ℕ, r * (k + 1) < 2 ^ k - 1 := by
  refine ⟨(2 * r + 1) * 2, ?_⟩
  rw [pow_mul]
  have h : 2 * r + 1 < 2 ^ (2 * r + 1) := Nat.lt_two_pow_self
  have h' : r * ((2 * r + 1) * 2 + 1) + 1 < (2 ^ (2 * r + 1)) ^ 2 := by
    nlinarith [Nat.mul_self_lt_mul_self h]
  omega

private theorem scale_add_le_one {C : ℝ≥0}
    (hC : ∀ x y : F, scale (x + y) ≤ C * max (scale x) (scale y))
    {D : ℝ≥0} (hD : ∀ n : ℕ, scale (n : F) ≤ D) {x y : F}
    (hx : scale x ≤ 1) (hy : scale y ≤ 1) : scale (x + y) ≤ 1 := by
  by_contra! h
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt (max C D) h
  obtain ⟨k, hk⟩ := large_two_pow r
  let n := 2 ^ k - 1
  have he : n + 1 = 2 ^ k := Nat.sub_add_cancel (Nat.one_le_pow k 2 (by decide))
  have hle : scale (x + y) ^ n ≤ C ^ k * D := by
    rw [← map_pow, add_pow, he]
    apply scale_sum_le hC
    intro i
    rw [map_mul, map_mul, map_pow, map_pow]
    have hi := (mul_le_of_le_one_left (show 0 ≤ scale y ^ (n - i) by positivity)
      (pow_le_one₀ (by positivity) hx (n := i))).trans (pow_le_one₀ (by positivity) hy)
    exact (mul_le_of_le_one_left (by positivity) hi).trans (hD _)
  have hr' : C ^ k * D ≤ scale (x + y) ^ (r * (k + 1)) := by
    rw [pow_mul, pow_succ]
    gcongr
    · exact (le_max_left _ _).trans hr.le
    · exact (le_max_right _ _).trans hr.le
  exact (pow_lt_pow_right₀ h hk).not_ge (hle.trans hr')

variable [T2Space F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

theorem compact_ring_of_nat_bound (hnd : ¬ DiscreteTopology F)
    {D : ℝ≥0} (hD : ∀ n : ℕ, scale (n : F) ≤ D) :
    ∃ R : Subring F, IsCompact (R : Set F) ∧ ∀ x : F, x ∈ R ∨ x⁻¹ ∈ R := by
  obtain ⟨C, _, hc⟩ := scale_add_bound hnd
  let A : Subring F := {
    carrier := {x : F | scale x ≤ 1}
    zero_mem' := by simp
    one_mem' := by simp
    neg_mem' := by intro x hx; exact (scale_neg x).le.trans hx
    add_mem' := fun hx hy => scale_add_le_one hc hD hx hy
    mul_mem' := by
      intro a b ha hb
      rw [mem_ofPred_eq, map_mul]
      exact (mul_le_of_le_one_left (by positivity) ha).trans hb }
  obtain ⟨S, hS, hs⟩ := scale_compact_bound hnd 1
  refine ⟨A.topologicalClosure, hS.of_isClosed_subset A.isClosed_topologicalClosure
    (closure_minimal (fun x hx => hs x hx) hS.isClosed), ?_⟩
  intro x
  by_cases h : scale x ≤ 1
  · exact Or.inl (A.le_topologicalClosure h)
  · right
    apply A.le_topologicalClosure
    change scale x⁻¹ ≤ 1
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (le_of_not_ge h)

omit [LocallyCompactSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] in
theorem column_of_ring (R : Subring F) (hR : IsCompact (R : Set F))
    (hr : ∀ x : F, x ∈ R ∨ x⁻¹ ∈ R) :
    ∃ K : Subgroup (GL (Fin 2) F), IsCompact (K : Set (GL (Fin 2) F)) ∧
      ∀ x y : F, ∃ k ∈ K, x * k.val 0 0 + y * k.val 1 0 = 0 := by
  let B : Set (Matrix (Fin 2) (Fin 2) F) := {a | ∀ i j, a i j ∈ R}
  have hB : IsCompact B :=
    isCompact_pi_infinite (fun _ : Fin 2 => isCompact_pi_infinite (fun _ : Fin 2 => hR))
  have h1 : (1 : Matrix (Fin 2) (Fin 2) F) ∈ B := by
    intro i j
    rw [Matrix.one_apply]
    split <;> simp
  have hm {a b} (ha : a ∈ B) (hb : b ∈ B) : a * b ∈ B := by
    intro i j
    rw [Matrix.mul_apply]
    exact R.sum_mem fun k _ => R.mul_mem (ha i k) (hb k j)
  let K : Subgroup (GL (Fin 2) F) := {
    carrier := {g | g.val ∈ B ∧ g.inv ∈ B}
    one_mem' := ⟨h1, h1⟩
    mul_mem' := fun ha hb => ⟨hm ha.1 hb.1, hm hb.2 ha.2⟩
    inv_mem' := fun ha => ⟨ha.2, ha.1⟩ }
  have hK : IsCompact (K : Set (GL (Fin 2) F)) := by
    have hc := hB.prod (MulOpposite.opHomeomorph.symm.isClosedEmbedding.isProperMap.isCompact_preimage hB)
    exact Units.isClosedEmbedding_embedProduct.isProperMap.isCompact_preimage hc
  refine ⟨K, hK, fun x y => ?_⟩
  have h (a : F) (ha : a ∈ R) : ∃ k ∈ K, k.val 0 0 = -a ∧ k.val 1 0 = 1 := by
    let k : GL (Fin 2) F := ⟨!![-a, 1; 1, 0], !![0, 1; 1, a],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
    refine ⟨k, ⟨?_, ?_⟩, rfl, rfl⟩ <;> intro i j <;>
      fin_cases i <;> fin_cases j <;> simp [k, ha, R.neg_mem ha]
  by_cases hx : x = 0
  · exact ⟨1, K.one_mem, by simp [hx]⟩
  rcases hr (y / x) with ha | ha
  · obtain ⟨k, hk, h0, h1'⟩ := h _ ha
    exact ⟨k, hk, by rw [h0, h1']; field_simp; ring⟩
  by_cases hy : y = 0
  · obtain ⟨k, hk, h0, h1'⟩ := h 0 R.zero_mem
    exact ⟨k, hk, by simp [h0, hy]⟩
  rw [inv_div] at ha
  let a := x / y
  let k : GL (Fin 2) F := ⟨!![1, 0; -a, 1], !![1, 0; a, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  have hk : k ∈ K := by
    refine ⟨?_, ?_⟩ <;> intro i j <;>
      fin_cases i <;> fin_cases j <;> simp [k, a, ha, R.neg_mem ha]
  refine ⟨k, hk, ?_⟩
  change x * 1 + y * -(x / y) = 0
  field_simp
  ring

end Langlands.TraceFormula.Local.ConstantTerm.GLTwo
