import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Affine chains and their barycentric subdivision

Let `Y` be a convex space over `ℝ` (`Convexity.ConvexSpace ℝ Y`). An affine simplex with `k`
vertices in `Y` is recorded by its tuple of vertices `Fin k → Y`, and an affine chain with `k`
vertices is a finitely supported `ℤ`-linear combination of such tuples
(`Langlands.Topology.AffineChain.Chain Y k`). Chains with `k + 1` vertices are the usual
`k`-dimensional chains; chains with no vertices form a copy of `ℤ`, so that `bd 0` is the
augmentation.

This file defines

* the boundary `bd k`, the alternating sum of the faces `v ∘ Fin.succAbove i`, and proves
  `bd k ∘ bd (k + 1) = 0`;
* the cone `cone y` from a point `y`, which puts `y` in front of every tuple, with
  `bd (cone y z) = z - cone y (bd z)`;
* the barycentric subdivision `sd k`, by the recursive formula of Hatcher, *Algebraic
  Topology*, Section 2.1, proof of Proposition 2.21, step (2):
  `sd (k + 1) [v] = cone (bary v) (sd k (bd [v]))`, where `bary v` is the barycenter of the
  vertices;
* the subdivision homotopy `T k`, by the recursion
  `T (k + 1) [v] = cone (bary v) ([v] - sd [v] - T k (bd [v]))`. This is a variant of Hatcher's
  cone construction `T λ = b_λ (λ - T ∂λ)` from the same step: it also subtracts the subdivided
  chain `sd [v]` inside the cone, so that the coned chain is a cycle. The two recursions define
  different maps (on a single vertex `[v]`, Hatcher's formula gives the degenerate simplex
  `[v, v]`, while here `sd [v] = [v]` and the cone is over `0`); both satisfy
  `bd ∘ T + T ∘ bd = id - sd`;
* the identities `bd ∘ sd = sd ∘ bd` and `bd ∘ T + T ∘ bd = id - sd`;
* the pushforward `push f` along a map `f : Y → Y'`, and the naturality of `bd`, `cone`, `sd`
  and `T` along affine maps.
-/

noncomputable section

open Convexity

namespace Langlands.Topology.AffineChain

variable (Y : Type*)

/-- Affine chains with `k` vertices in `Y`: finitely supported integer combinations of vertex
tuples `Fin k → Y`. -/
abbrev Chain (k : ℕ) := (Fin k → Y) →₀ ℤ

variable {Y}

/-! ### The boundary -/

/-- The boundary of affine chains: the alternating sum of the faces obtained by deleting one
vertex. On chains with one vertex it is the augmentation. -/
def bd (k : ℕ) : Chain Y (k + 1) →ₗ[ℤ] Chain Y k :=
  ∑ i : Fin (k + 1), ((-1 : ℤ) ^ (i : ℕ)) •
    Finsupp.lmapDomain ℤ ℤ (fun v : Fin (k + 1) → Y => v ∘ i.succAbove)

lemma bd_single (k : ℕ) (v : Fin (k + 1) → Y) :
    bd k (Finsupp.single v 1) =
      ∑ i : Fin (k + 1), ((-1 : ℤ) ^ (i : ℕ)) • Finsupp.single (v ∘ i.succAbove) 1 := by
  simp [bd, LinearMap.sum_apply, Finsupp.mapDomain_single]

/-- The first simplicial identity, for the face maps `Fin.succAbove`. -/
lemma succAbove_comp_succAbove {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    (j.succ.succAbove ∘ i.succAbove : Fin n → Fin (n + 2)) =
      i.castSucc.succAbove ∘ j.succAbove := by
  funext a
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  rcases a with ⟨a, ha⟩
  simp only [Fin.le_def] at h
  simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> simp [Fin.ext_iff] at * <;> omega

/-- The involution of the pairs of face indices which pairs the cancelling terms of
`bd ∘ bd`. -/
def swapFace {k : ℕ} (x : Fin (k + 2) × Fin (k + 1)) : Fin (k + 2) × Fin (k + 1) :=
  if h : (x.2 : ℕ) < x.1 then
    (x.2.castSucc, x.1.pred (by rintro h'; simp [h'] at h))
  else
    (x.2.succ, x.1.castLT (by have := x.2.isLt; omega))

lemma swapFace_swapFace {k : ℕ} (x : Fin (k + 2) × Fin (k + 1)) :
    swapFace (swapFace x) = x := by
  rcases x with ⟨a, b⟩
  by_cases h : (b : ℕ) < a
  · have h' : ¬ ((a.pred (by rintro h'; simp [h'] at h) : Fin (k + 1)) : ℕ) <
        (b.castSucc : Fin (k + 2)) := by
      simp only [Fin.val_pred, Fin.val_castSucc]; omega
    simp only [swapFace, h, dite_true]
    simp only [h', dite_false, Fin.succ_pred, Fin.castLT_castSucc]
  · have h' : ((a.castLT (by have := b.isLt; omega) : Fin (k + 1)) : ℕ) <
        (b.succ : Fin (k + 2)) := by
      simp only [Fin.val_castLT, Fin.val_succ]; omega
    simp only [swapFace, h, dite_false]
    simp only [h', dite_true, Fin.pred_succ, Fin.castSucc_castLT]

lemma swapFace_ne {k : ℕ} (x : Fin (k + 2) × Fin (k + 1)) : swapFace x ≠ x := by
  rcases x with ⟨a, b⟩
  by_cases h : (b : ℕ) < a
  · simp only [swapFace, h, dite_true, ne_eq, Prod.mk.injEq, not_and]
    intro h'
    simp [Fin.ext_iff] at h'
    omega
  · simp only [swapFace, h, dite_false, ne_eq, Prod.mk.injEq, not_and]
    intro h'
    simp [Fin.ext_iff] at h'
    omega

lemma swapFace_comp {k : ℕ} (x : Fin (k + 2) × Fin (k + 1)) :
    ((swapFace x).1.succAbove ∘ (swapFace x).2.succAbove : Fin k → Fin (k + 2)) =
      x.1.succAbove ∘ x.2.succAbove := by
  rcases x with ⟨a, b⟩
  by_cases h : (b : ℕ) < a
  · simp only [swapFace, h, dite_true]
    have hle : b ≤ a.pred (by rintro h'; simp [h'] at h) := by
      simp only [Fin.le_def, Fin.val_pred]; omega
    have := succAbove_comp_succAbove hle
    rw [Fin.succ_pred] at this
    exact this.symm
  · simp only [swapFace, h, dite_false]
    have hle : a.castLT (by have := b.isLt; omega) ≤ b := by
      simp only [Fin.le_def, Fin.val_castLT]; omega
    have := succAbove_comp_succAbove hle
    rw [Fin.castSucc_castLT] at this
    exact this

lemma swapFace_sign {k : ℕ} (x : Fin (k + 2) × Fin (k + 1)) :
    (-1 : ℤ) ^ ((swapFace x).1 : ℕ) * (-1 : ℤ) ^ ((swapFace x).2 : ℕ) =
      -((-1 : ℤ) ^ (x.1 : ℕ) * (-1 : ℤ) ^ (x.2 : ℕ)) := by
  rcases x with ⟨a, b⟩
  rw [← pow_add, ← pow_add]
  by_cases h : (b : ℕ) < a
  · simp only [swapFace, h, dite_true, Fin.val_castSucc, Fin.val_pred]
    obtain ⟨c, hc⟩ : ∃ c, (a : ℕ) = c + 1 := ⟨(a : ℕ) - 1, by omega⟩
    rw [hc, Nat.add_sub_cancel, show c + 1 + (b : ℕ) = (b + c) + 1 by omega, pow_succ]
    ring
  · simp only [swapFace, h, dite_false, Fin.val_succ, Fin.val_castLT]
    rw [show (b : ℕ) + 1 + a = (a + b) + 1 by omega, pow_succ]
    ring

theorem bd_bd_single (k : ℕ) (v : Fin (k + 2) → Y) :
    bd k (bd (k + 1) (Finsupp.single v 1)) = 0 := by
  rw [bd_single, map_sum]
  simp only [map_zsmul, bd_single, Finset.smul_sum, smul_smul, Function.comp_assoc]
  rw [← Fintype.sum_prod_type'
    (f := fun (a : Fin (k + 2)) (b : Fin (k + 1)) =>
      ((-1 : ℤ) ^ (a : ℕ) * (-1 : ℤ) ^ (b : ℕ)) • Finsupp.single (v ∘ a.succAbove ∘ b.succAbove) 1)]
  refine Finset.sum_involution (fun x _ => swapFace x) ?_ ?_ (fun _ _ => Finset.mem_univ _)
    (fun x _ => swapFace_swapFace x)
  · intro x _
    rw [swapFace_sign, ← Function.comp_assoc, swapFace_comp, Function.comp_assoc, neg_smul,
      add_neg_cancel]
  · intro x _ _
    exact swapFace_ne x

theorem bd_comp_bd (k : ℕ) : bd k ∘ₗ bd (k + 1) = (0 : Chain Y (k + 2) →ₗ[ℤ] Chain Y k) := by
  refine Finsupp.lhom_ext' fun v => LinearMap.ext_ring ?_
  simpa using bd_bd_single k v

theorem bd_bd (k : ℕ) (z : Chain Y (k + 2)) : bd k (bd (k + 1) z) = 0 :=
  LinearMap.congr_fun (bd_comp_bd k) z

/-! ### Cones -/

/-- The cone from a point `y`: put `y` in front of every vertex tuple. -/
def cone {k : ℕ} (y : Y) : Chain Y k →ₗ[ℤ] Chain Y (k + 1) :=
  Finsupp.lmapDomain ℤ ℤ (fun v : Fin k → Y => (Fin.cons y v : Fin (k + 1) → Y))

lemma cone_single {k : ℕ} (y : Y) (v : Fin k → Y) :
    cone y (Finsupp.single v 1) = Finsupp.single (Fin.cons y v : Fin (k + 1) → Y) 1 := by
  simp [cone, Finsupp.mapDomain_single]

lemma cons_comp_succAbove_succ {k : ℕ} (y : Y) (v : Fin (k + 1) → Y) (i : Fin (k + 1)) :
    ((Fin.cons y v : Fin (k + 2) → Y) ∘ i.succ.succAbove) =
      (Fin.cons y (v ∘ i.succAbove) : Fin (k + 1) → Y) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp
  · simp [Fin.succ_succAbove_succ]

theorem bd_cone_zero (y : Y) (z : Chain Y 0) : bd 0 (cone y z) = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp [hz, hw]
  | single v a =>
    have e : Finsupp.single v a = a • Finsupp.single v (1 : ℤ) := by simp
    rw [e, map_zsmul, map_zsmul, cone_single, bd_single]
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.val_zero,
      pow_zero, one_smul]
    congr 2

theorem bd_cone (k : ℕ) (y : Y) (z : Chain Y (k + 1)) :
    bd (k + 1) (cone y z) = z - cone y (bd k z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]; abel
  | single v a =>
    have e : Finsupp.single v a = a • Finsupp.single v (1 : ℤ) := by simp
    rw [e, map_zsmul, map_zsmul, map_zsmul, map_zsmul, ← smul_sub]
    congr 1
    rw [cone_single, bd_single, Fin.sum_univ_succ, bd_single, map_sum]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.succAbove_zero, map_zsmul, cone_single,
      Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib,
      cons_comp_succAbove_succ]
    rw [sub_eq_add_neg]
    congr 2

/-! ### Naturality -/

variable {Y' : Type*}

/-- Pushforward of affine chains along a map of the vertices. -/
def push (f : Y → Y') (k : ℕ) : Chain Y k →ₗ[ℤ] Chain Y' k :=
  Finsupp.lmapDomain ℤ ℤ (fun v : Fin k → Y => f ∘ v)

lemma push_single (f : Y → Y') {k : ℕ} (v : Fin k → Y) :
    push f k (Finsupp.single v 1) = Finsupp.single (f ∘ v) 1 := by
  simp [push, Finsupp.mapDomain_single]

theorem push_bd (f : Y → Y') (k : ℕ) (z : Chain Y (k + 1)) :
    push f k (bd k z) = bd k (push f (k + 1) z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp [hz, hw]
  | single v a =>
    have e : Finsupp.single v a = a • Finsupp.single v (1 : ℤ) := by simp
    rw [e]
    simp only [map_zsmul, push_single, bd_single, map_sum, Function.comp_assoc]

theorem push_cone (f : Y → Y') {k : ℕ} (y : Y) (z : Chain Y k) :
    push f (k + 1) (cone y z) = cone (f y) (push f k z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp [hz, hw]
  | single v a =>
    have e : Finsupp.single v a = a • Finsupp.single v (1 : ℤ) := by simp
    rw [e]
    simp only [map_zsmul, push_single, cone_single, Fin.comp_cons]

/-! ### Barycentric subdivision -/

variable [ConvexSpace ℝ Y]

/-- The barycenter of a tuple of points of a convex space. -/
def bary {k : ℕ} (v : Fin (k + 1) → Y) : Y :=
  iConvexComb (StdSimplex.barycenter : StdSimplex ℝ (Fin (k + 1))) v

/-- Barycentric subdivision of affine chains, by Hatcher's recursion
`sd (k + 1) [v] = cone (bary v) (sd k (bd [v]))`, starting from the identity on chains with no
vertices. -/
def sd : (k : ℕ) → Chain Y k →ₗ[ℤ] Chain Y k
  | 0 => LinearMap.id
  | k + 1 => Finsupp.linearCombination ℤ
      (fun v : Fin (k + 1) → Y => cone (bary v) (sd k (bd k (Finsupp.single v 1))))

lemma sd_zero : (sd 0 : Chain Y 0 →ₗ[ℤ] Chain Y 0) = LinearMap.id := rfl

lemma sd_succ_single (k : ℕ) (v : Fin (k + 1) → Y) :
    sd (k + 1) (Finsupp.single v 1) = cone (bary v) (sd k (bd k (Finsupp.single v 1))) := by
  simp [sd]

/-- The subdivision homotopy, by the recursion
`T (k + 1) [v] = cone (bary v) ([v] - sd [v] - T k (bd [v]))`, with `T 0 = 0`. This is a variant
of Hatcher's cone construction `T λ = b_λ (λ - T ∂λ)` (*Algebraic Topology*, Section 2.1, proof of
Proposition 2.21, step (2)) that also subtracts the subdivided chain `sd [v]` inside the cone; the
coned chain is then a cycle, and `bd_T` follows from `bd_cone`. -/
def T : (k : ℕ) → Chain Y k →ₗ[ℤ] Chain Y (k + 1)
  | 0 => 0
  | k + 1 => Finsupp.linearCombination ℤ
      (fun v : Fin (k + 1) → Y => cone (bary v)
        (Finsupp.single v 1 - sd (k + 1) (Finsupp.single v 1) - T k (bd k (Finsupp.single v 1))))

lemma T_zero : (T 0 : Chain Y 0 →ₗ[ℤ] Chain Y 1) = 0 := rfl

lemma T_succ_single (k : ℕ) (v : Fin (k + 1) → Y) :
    T (k + 1) (Finsupp.single v 1) = cone (bary v)
      (Finsupp.single v 1 - sd (k + 1) (Finsupp.single v 1) - T k (bd k (Finsupp.single v 1))) := by
  simp [T]

/-- Subdivision commutes with the boundary. -/
theorem bd_comp_sd (k : ℕ) :
    bd k ∘ₗ sd (k + 1) = (sd k ∘ₗ bd k : Chain Y (k + 1) →ₗ[ℤ] Chain Y k) := by
  induction k with
  | zero =>
    refine Finsupp.lhom_ext' fun v => LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply]
    rw [sd_succ_single, bd_cone_zero]
  | succ k ih =>
    refine Finsupp.lhom_ext' fun v => LinearMap.ext_ring ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply]
    rw [sd_succ_single, bd_cone, ← LinearMap.comp_apply (bd k), ih, LinearMap.comp_apply,
      bd_bd, map_zero, map_zero, sub_zero]

theorem bd_sd (k : ℕ) (z : Chain Y (k + 1)) : bd k (sd (k + 1) z) = sd k (bd k z) :=
  LinearMap.congr_fun (bd_comp_sd k) z

/-- The subdivision homotopy: `bd ∘ T + T ∘ bd = id - sd`. -/
theorem bd_T (k : ℕ) (z : Chain Y (k + 1)) :
    bd (k + 1) (T (k + 1) z) + T k (bd k z) = z - sd (k + 1) z := by
  induction k with
  | zero =>
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z w hz hw =>
      rw [map_add, map_add, map_add, map_add, add_add_add_comm, hz, hw, map_add]; abel
    | single v a =>
      have e : Finsupp.single v a = a • Finsupp.single v (1 : ℤ) := by simp
      rw [e]
      simp only [map_zsmul, ← smul_add, ← smul_sub]
      congr 1
      simp only [T_succ_single, T_zero, LinearMap.zero_apply, sub_zero, add_zero, bd_cone, map_sub,
        bd_sd, sd_zero, LinearMap.id_apply]
      abel
  | succ k ih =>
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z w hz hw =>
      rw [map_add, map_add, map_add, map_add, add_add_add_comm, hz, hw, map_add]; abel
    | single v a =>
      have e : Finsupp.single v a = a • Finsupp.single v (1 : ℤ) := by simp
      rw [e]
      simp only [map_zsmul, ← smul_add, ← smul_sub]
      congr 1
      have h := ih (bd (k + 1) (Finsupp.single v 1))
      rw [bd_bd, map_zero, add_zero] at h
      rw [T_succ_single, bd_cone]
      simp only [map_sub]
      rw [bd_sd, h, map_sub]
      abel

/-! ### Naturality of the subdivision -/

variable [ConvexSpace ℝ Y']

lemma bary_map {f : Y → Y'} (hf : IsAffineMap ℝ f) {k : ℕ} (v : Fin (k + 1) → Y) :
    f (bary v) = bary (f ∘ v) :=
  hf.map_iConvexComb _ v

theorem push_sd {f : Y → Y'} (hf : IsAffineMap ℝ f) (k : ℕ) (z : Chain Y k) :
    push f k (sd k z) = sd k (push f k z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z w hz hw => simp [hz, hw]
    | single v a =>
      have e : Finsupp.single v a = a • Finsupp.single v (1 : ℤ) := by simp
      rw [e]
      simp only [map_zsmul]
      congr 1
      rw [sd_succ_single, push_cone, ih, push_bd, push_single, sd_succ_single, bary_map hf]

theorem push_T {f : Y → Y'} (hf : IsAffineMap ℝ f) (k : ℕ) (z : Chain Y k) :
    push f (k + 1) (T k z) = T k (push f k z) := by
  induction k with
  | zero => simp [T_zero]
  | succ k ih =>
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z w hz hw => simp [hz, hw]
    | single v a =>
      have e : Finsupp.single v a = a • Finsupp.single v (1 : ℤ) := by simp
      rw [e]
      simp only [map_zsmul]
      congr 1
      rw [T_succ_single, push_cone, push_single, T_succ_single, ← bary_map hf]
      congr 1
      rw [map_sub, map_sub, ih, push_bd, push_sd hf, push_single]

end Langlands.Topology.AffineChain
