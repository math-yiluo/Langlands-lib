import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-! # Thom's lemma on relaxed sign conditions of the derivatives of a real polynomial -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Topology.SemialgebraicTriangulation.Cylindrical

open Polynomial

/-- The relaxed sign condition: `v` has sign `σ` or is zero. -/
def RelSign (σ : SignType) (v : ℝ) : Prop :=
  (0 ≤ σ → 0 ≤ v) ∧ (σ ≤ 0 → v ≤ 0)

lemma relSign_of_sign_eq {σ : SignType} {v : ℝ} (h : SignType.sign v = σ) : RelSign σ v := by
  subst h
  constructor
  · intro h
    exact sign_nonneg_iff.1 h
  · intro h
    exact sign_nonpos_iff.1 h

lemma relSign_zero_iff {v : ℝ} : RelSign 0 v ↔ v = 0 :=
  ⟨fun h => le_antisymm (h.2 le_rfl) (h.1 le_rfl), fun h => ⟨fun _ => h.ge, fun _ => h.le⟩⟩

lemma relSign_at_zero (σ : SignType) : RelSign σ 0 :=
  ⟨fun _ => le_rfl, fun _ => le_rfl⟩

lemma RelSign.of_le_of_le {σ : SignType} {u v w : ℝ} (hu : RelSign σ u) (hw : RelSign σ w)
    (huv : u ≤ v) (hvw : v ≤ w) : RelSign σ v :=
  ⟨fun h => (hu.1 h).trans huv, fun h => hvw.trans (hw.2 h)⟩

lemma isClosed_relSign (σ : SignType) : IsClosed {v : ℝ | RelSign σ v} := by
  have : {v : ℝ | RelSign σ v} = {v | 0 ≤ σ → 0 ≤ v} ∩ {v | σ ≤ 0 → v ≤ 0} := rfl
  rw [this]
  refine IsClosed.inter ?_ ?_
  · by_cases h : 0 ≤ σ
    · simp only [h, true_implies]
      exact isClosed_Ici (a := (0 : ℝ))
    · simp only [h, false_implies, Set.ofPred_true]
      exact isClosed_univ
  · by_cases h : σ ≤ 0
    · simp only [h, true_implies]
      exact isClosed_Iic (a := (0 : ℝ))
    · simp only [h, false_implies, Set.ofPred_true]
      exact isClosed_univ

/-- The set of points where every derivative `f^(k)` satisfies the relaxed sign condition
`σ k`. -/
def thomSet (f : ℝ[X]) (σ : ℕ → SignType) : Set ℝ :=
  {t | ∀ k, RelSign (σ k) ((derivative^[k] f).eval t)}

lemma mem_thomSet_iff {f : ℝ[X]} {σ : ℕ → SignType} {t : ℝ} :
    t ∈ thomSet f σ ↔
      RelSign (σ 0) (f.eval t) ∧ t ∈ thomSet (derivative f) (fun k => σ (k + 1)) := by
  constructor
  · intro h
    refine ⟨h 0, fun k => ?_⟩
    have := h (k + 1)
    rwa [Function.iterate_succ_apply] at this
  · rintro ⟨h0, h⟩ k
    cases k with
    | zero => exact h0
    | succ k =>
      rw [Function.iterate_succ_apply]
      exact h k

lemma thomSet_zero (σ : ℕ → SignType) : thomSet 0 σ = Set.univ := by
  ext t
  simp only [thomSet, iterate_derivative_zero, eval_zero, Set.mem_ofPred_eq, Set.mem_univ,
    iff_true]
  exact fun k => relSign_at_zero _

/-- The inductive step of Thom's lemma: if the relaxed sign set of the derivatives of `f'` is
order-connected, then `f` is monotone or antitone on it, so the relaxed sign set of `f` and its
derivatives is order-connected as well. -/
lemma ordConnected_thomSet_of_derivative {f : ℝ[X]} {σ : ℕ → SignType}
    (h : (thomSet (derivative f) (fun k => σ (k + 1))).OrdConnected) :
    (thomSet f σ).OrdConnected := by
  set S := thomSet (derivative f) (fun k => σ (k + 1))
  have hS1 : ∀ t ∈ S, RelSign (σ 1) ((derivative f).eval t) := fun t ht => ht 0
  have hconv : Convex ℝ S := h.convex
  have hmono : MonotoneOn (fun t => f.eval t) S ∨ AntitoneOn (fun t => f.eval t) S := by
    by_cases hσ : 0 ≤ σ 1
    · left
      refine monotoneOn_of_deriv_nonneg hconv f.continuous.continuousOn
        f.differentiable.differentiableOn fun t ht => ?_
      rw [Polynomial.deriv]
      exact (hS1 t (interior_subset ht)).1 hσ
    · right
      refine antitoneOn_of_deriv_nonpos hconv f.continuous.continuousOn
        f.differentiable.differentiableOn fun t ht => ?_
      rw [Polynomial.deriv]
      exact (hS1 t (interior_subset ht)).2 (le_of_not_ge hσ)
  refine ⟨fun a ha b hb t ht => ?_⟩
  rw [mem_thomSet_iff] at ha hb ⊢
  have htS : t ∈ S := h.out ha.2 hb.2 ht
  refine ⟨?_, htS⟩
  rcases hmono with hm | hm
  · exact ha.1.of_le_of_le hb.1 (hm ha.2 htS ht.1) (hm htS hb.2 ht.2)
  · exact hb.1.of_le_of_le ha.1 (hm htS hb.2 ht.2) (hm ha.2 htS ht.1)

/-- Thom's lemma: the set of points where all derivatives of a real polynomial satisfy
prescribed relaxed sign conditions is order-connected (an interval, possibly empty). -/
theorem ordConnected_thomSet (f : ℝ[X]) (σ : ℕ → SignType) : (thomSet f σ).OrdConnected := by
  suffices ∀ d (f : ℝ[X]), f.natDegree ≤ d → ∀ σ, (thomSet f σ).OrdConnected from
    this _ f le_rfl σ
  intro d
  induction d with
  | zero =>
    intro f hf σ
    apply ordConnected_thomSet_of_derivative
    rw [derivative_of_natDegree_zero (Nat.le_zero.1 hf), thomSet_zero]
    exact Set.ordConnected_univ
  | succ d ih =>
    intro f hf σ
    apply ordConnected_thomSet_of_derivative
    exact ih _ ((natDegree_derivative_le f).trans (by omega)) _

/-- For a nonzero polynomial and a sign condition requiring `f = 0`, the relaxed sign set is
empty or a single point. -/
theorem thomSet_subsingleton {f : ℝ[X]} (hf : f ≠ 0) {σ : ℕ → SignType} (hσ : σ 0 = 0) :
    (thomSet f σ).Subsingleton := by
  have hsub : thomSet f σ ⊆ (f.roots.toFinset : Set ℝ) := by
    intro t ht
    have h0 := ht 0
    rw [hσ, Function.iterate_zero_apply, relSign_zero_iff] at h0
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hf]
    exact h0
  intro a ha b hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hab | hab
  · exact Set.Icc_infinite hab
      ((Finset.finite_toSet _).subset (((ordConnected_thomSet f σ).out ha hb).trans hsub))
  · exact Set.Icc_infinite hab
      ((Finset.finite_toSet _).subset (((ordConnected_thomSet f σ).out hb ha).trans hsub))

end Langlands.Topology.SemialgebraicTriangulation.Cylindrical
