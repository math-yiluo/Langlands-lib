import Langlands.Stabilization.TwistedElliptic.RootOrbitSystem
import Mathlib.LinearAlgebra.RootSystem.Base

/-! # Descent to simple roots under the fixed Weyl group -/

noncomputable section

namespace Langlands.Stabilization.TwistedElliptic.RootOrbit.Twist

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  (T : Twist P) (B : P.Base) [Fintype ι]
  (hpos : ∀ i, B.IsPos i ↔ 0 < P.toLinearMap (P.root i) T.ν)
  (hstab : ∀ a ∈ B.support, ∀ n : ℕ, (T.σ ^ n) a ∈ B.support)

include hpos in
theorem pos_norm {b : ι} (hb : B.IsPos b) : 0 < P.toLinearMap (T.N b) T.ν := by
  rw [N, map_sum, LinearMap.sum_apply]
  exact Finset.sum_pos (fun i _ => (T.pos_iff_pow i b).mpr ((hpos b).mp hb))
    ⟨0, Finset.mem_range.mpr (T.per_pos b)⟩

include hpos in
theorem neg_norm {b : ι} (hb : ¬ B.IsPos b) : P.toLinearMap (T.N b) T.ν < 0 := by
  have hn : B.IsPos (P.reflectionPerm b b) := by
    rw [B.isPos_iff, show B.height (P.reflectionPerm b b) = -B.height b from
      B.height_reflectionPerm_self b]
    have := B.height_ne_zero b
    rw [B.isPos_iff] at hb
    omega
  have h := T.pos_norm B hpos hn
  rwa [T.N_neg, map_neg, LinearMap.neg_apply, neg_pos] at h

/-- Some simple root pairs positively with the orbit sum of a positive root. -/
theorem exists_simple_pos {b : ι} (hb : B.IsPos b) :
    ∃ a ∈ B.support, 0 < P.toLinearMap (T.N b) (P.coroot a) := by
  by_contra! h
  have hs (a : ι) (ha : a ∈ B.support) : P.RootForm (T.N b) (P.root a) ≤ 0 := by
    have hle := mul_nonpos_of_nonpos_of_nonneg (h a ha) (rootForm_root_pos (P := P) a).le
    rw [pairing_mul_rootForm] at hle
    omega
  apply (T.rootForm_N_root_pos b).not_ge
  refine hb.induction_on_add (p := fun j => P.RootForm (T.N b) (P.root j) ≤ 0) hs ?_
  intro i j k he hi hj
  rw [he, map_add]
  exact add_nonpos hi (hs j hj)

open Classical in
/-- A height counting the simple summands outside a specified orbit. -/
def outside (a : ι) : P.rootSpan ℤ →ₗ[ℤ] ℤ :=
  B.toWeightBasisInt.constr ℤ fun j => if ∃ n : ℕ, (T.σ ^ n) a = j.val then 0 else 1

open Classical in
omit [Fintype ι] in
theorem outside_simple (a i : ι) (hi : i ∈ B.support) :
    T.outside B a (P.rootSpanMem ℤ i) = if ∃ n : ℕ, (T.σ ^ n) a = i then 0 else 1 := by
  have h : P.rootSpanMem ℤ i = B.toWeightBasisInt ⟨i, hi⟩ := by ext; simp
  rw [h, outside, Module.Basis.constr_basis]

/-- A positive root of outside height zero has restriction a positive
integer multiple of the restriction of `a`. -/
theorem outside_pos (a : ι) {b : ι} (hb : B.IsPos b) :
    0 ≤ T.outside B a (P.rootSpanMem ℤ b) ∧
    (T.outside B a (P.rootSpanMem ℤ b) = 0 → ∃ m : ℤ, 0 < m ∧ ∀ e,
      P.toLinearMap (P.root b) (T.Nc e) = m * P.toLinearMap (P.root a) (T.Nc e)) := by
  classical
  let Q (b : ι) := 0 ≤ T.outside B a (P.rootSpanMem ℤ b) ∧
    (T.outside B a (P.rootSpanMem ℤ b) = 0 → ∃ m : ℤ, 0 < m ∧ ∀ e,
      P.toLinearMap (P.root b) (T.Nc e) = m * P.toLinearMap (P.root a) (T.Nc e))
  have simple (j : ι) (hj : j ∈ B.support) : Q j := by
    unfold Q
    rw [T.outside_simple B a j hj]
    split_ifs with h
    · obtain ⟨n, rfl⟩ := h
      refine ⟨le_rfl, fun _ => ⟨1, by decide, fun e => ?_⟩⟩
      rw [one_mul, T.pairing_fixed n a (T.θ'_Nc e)]
    · exact ⟨by decide, fun h => absurd h one_ne_zero⟩
  refine hb.induction_on_add (p := Q) simple ?_
  intro i j k he hi hj
  have he' : P.rootSpanMem ℤ k = P.rootSpanMem ℤ i + P.rootSpanMem ℤ j := Subtype.ext he
  have hj' := simple j hj
  unfold Q at hi hj' ⊢
  rw [he', map_add]
  refine ⟨add_nonneg hi.1 hj'.1, fun hz => ?_⟩
  obtain ⟨hi0, hj0⟩ := (add_eq_zero_iff_of_nonneg hi.1 hj'.1).mp hz
  obtain ⟨p, hp, hp'⟩ := hi.2 hi0
  obtain ⟨q, hq, hq'⟩ := hj'.2 hj0
  refine ⟨p + q, add_pos hp hq, fun e => ?_⟩
  rw [he, map_add, LinearMap.add_apply, hp', hq', add_mul]

include hpos in
theorem outside_norm (a : ι) {b : ι} (hb : B.IsPos b) :
    T.outside B a (P.rootSpanMem ℤ b) ≤ T.outside B a ⟨T.N b, T.N_mem b⟩ := by
  have he : (⟨T.N b, T.N_mem b⟩ : P.rootSpan ℤ) =
      ∑ i ∈ Finset.range (T.per b), P.rootSpanMem ℤ ((T.σ ^ i) b) := by
    ext
    simp [N]
  rw [he, map_sum]
  have h0 : 0 ∈ Finset.range (T.per b) := Finset.mem_range.mpr (T.per_pos b)
  have hn (i : ℕ) (_ : i ∈ Finset.range (T.per b)) :=
    (T.outside_pos B a ((hpos _).mpr ((T.pos_iff_pow i b).mpr ((hpos b).mp hb)))).1
  simpa only [pow_zero, Equiv.Perm.one_apply] using Finset.single_le_sum hn h0

include hpos hstab in
/-- A simple folded reflection cannot cross the positive chamber on a
nonlong root, unless that root already belongs to the simple orbit. -/
theorem pos_folded [P.IsReduced] {a b : ι} (ha : a ∈ B.support) (hb : B.IsPos b)
    (hl : ¬ T.long b) (hn : b ∉ B.support) : B.IsPos (T.W (T.cc a) b) := by
  classical
  by_contra h
  let z := T.W (T.cc a) b
  let y := P.reflectionPerm z z
  have hy : B.IsPos y := by
    have hu : ¬ B.IsPos z := h
    rw [B.isPos_iff] at hu
    rw [B.isPos_iff, show B.height y = -B.height z from B.height_reflectionPerm_self z]
    have := B.height_ne_zero z
    omega
  let v (i : ι) : P.rootSpan ℤ := ⟨T.N i, T.N_mem i⟩
  have hv : T.outside B a (v a) = 0 := by
    have he : v a = ∑ i ∈ Finset.range (T.per a), P.rootSpanMem ℤ ((T.σ ^ i) a) := by
      ext
      simp [v, N]
    rw [he, map_sum]
    exact Finset.sum_eq_zero fun i _ => (T.outside_simple B a _ (hstab a ha i)).trans
      (ite_eq_left ⟨i, rfl⟩)
  have he : v y = -(v b - P.toLinearMap (T.N b) (P.coroot (T.cc a)) • v a) := by
    apply Subtype.ext
    change T.N (P.reflectionPerm z z) = -(T.N b - _ • T.N a)
    rw [T.N_neg, show z = T.W (T.cc a) b from rfl, T.N_W _ (T.S_cc a), T.N_cc]
  have he' : T.outside B a (v y) = -T.outside B a (v b) := by
    rw [he, map_neg, map_sub, map_smul, hv, smul_zero, sub_zero]
  have hle : 0 ≤ T.outside B a (v y) :=
    (T.outside_pos B a hy).1.trans (T.outside_norm B hpos a hy)
  rw [he', neg_nonneg] at hle
  have h0 := (T.outside_norm B hpos a hb).trans hle
  obtain ⟨m, hm, hm'⟩ := (T.outside_pos B a hb).2 (le_antisymm h0 (T.outside_pos B a hb).1)
  rcases T.orbit_compare a b m 1 hm (by decide) (by intro e; rw [one_mul, hm' e]) with
    ⟨_, n, rfl⟩ | ⟨_, hS, he⟩ | ⟨he, _⟩
  · exact hn (hstab a ha n)
  · exact hl ⟨a, hS, he⟩
  · omega

include hpos hstab in
/-- Induction on nonlong roots by fixed Weyl elements. -/
theorem induction_nonlong [P.IsReduced] {Q : ι → Prop}
    (simple : ∀ a ∈ B.support, Q a)
    (step : ∀ a, T.S a = 2 → ∀ b, Q (T.W a b) → Q b) (b : ι) (hl : ¬ T.long b) : Q b := by
  classical
  have hpositive (x : ι) (hx : ¬ T.long x) (hp : B.IsPos x) : Q x := by
    generalize he : (P.toLinearMap (T.N x) T.ν).toNat = n
    induction n using Nat.strong_induction_on generalizing x with
    | h n ih =>
      by_cases hs : x ∈ B.support
      · exact simple x hs
      obtain ⟨a, ha, hap⟩ := T.exists_simple_pos B hp
      have hz := T.pos_folded B hpos hstab ha hp hx hs
      apply step _ (T.S_cc a)
      refine ih _ ?_ _ ((T.long_W _ (T.S_cc a) x).not.mpr hx) hz rfl
      have hN := T.pos_norm B hpos hp
      have hA := T.pos_norm B hpos (B.isPos_of_mem_support ha)
      have hm := mul_pos (mul_pos (T.scale_pos a) hap) hA
      rw [T.N_W _ (T.S_cc a), T.N_cc, T.pairing_cc a (T.θ_N x), map_sub,
        LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      omega
  by_cases hp : B.IsPos b
  · exact hpositive b hl hp
  apply step _ (T.S_cc b)
  apply hpositive _ ((T.long_W _ (T.S_cc b) b).not.mpr hl)
  by_contra hn
  have h := T.neg_norm B hpos hn
  rw [T.N_W _ (T.S_cc b), T.N_cc, T.pairing_cc b (T.θ_N b), T.pairing_N_self,
    T.scale_mul_S, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul] at h
  have := T.neg_norm B hpos hp
  omega

end Langlands.Stabilization.TwistedElliptic.RootOrbit.Twist
