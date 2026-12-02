import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic

/-!
# Isolation of one term in a finite sum of products of independent functions

Let `K` be a finite index type and, at each place `p` of a finite set `P`, let each `k : K`
carry a label `κ p k` and a function `t p k · e p (κ p k)` on a set `X p` of tests, where the
functions `e p γ` attached to the labels that occur are linearly independent. If
`∑ k, a k · ∏_{p ∈ P} t p k · e p (κ p k) (x p) = 0` for all tests `x`, then for every `k₀`
the coefficients `a k · ∏_{p ∈ P} t p k` over the indices `k` with the same labels as `k₀` at
every place of `P` have sum zero.

* `sum_labelFibre_eq_zero` is the case of one place, with a second variable `y` carried along.
* `sum_productLabelFibre_eq_zero` is the case of a finite set of places, by induction on `P`.

In the comparison of trace formulas the labels are the distribution characters of the local
components (linearly independent for pairwise inequivalent irreducible representations), or
the central characters of the local components together with the value of a fixed test
function (linearly independent by Dedekind's lemma).
-/

open Finset

namespace Langlands.TraceFormula

/-- One-place isolation. If the functions `e γ`, for the labels `γ = κ k` that occur, are
linearly independent and `∑ k, t k · e (κ k) x · b k y = 0` for all `x` and `y`, then for every
`k₀` and `y` the sum of `t k · b k y` over the indices `k` with `κ k = κ k₀` is zero. -/
theorem sum_labelFibre_eq_zero {K C X Y : Type*} [Fintype K] [DecidableEq C]
    (κ : K → C) (e : C → X → ℂ) (t : K → ℂ) (b : K → Y → ℂ)
    (hlin : LinearIndependent ℂ (fun γ : Set.range κ => e γ))
    (hsum : ∀ x y, ∑ k, t k * e (κ k) x * b k y = 0) (k₀ : K) (y : Y) :
    ∑ k with κ k = κ k₀, t k * b k y = 0 := by
  classical
  let φ : K → Set.range κ := Set.rangeFactorization κ
  let s : Finset (Set.range κ) := univ.image φ
  let g : Set.range κ → ℂ := fun γ => ∑ k with φ k = γ, t k * b k y
  have hcomb : ∑ γ ∈ s, g γ • e γ = 0 := by
    funext x
    have hfib := Finset.sum_fiberwise_of_maps_to (s := (univ : Finset K)) (t := s) (g := φ)
      (fun k _ => mem_image_of_mem φ (mem_univ k)) (fun k => t k * e (κ k) x * b k y)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← hsum x y, ← hfib]
    refine sum_congr rfl fun γ _ => ?_
    simp only [g, sum_mul]
    refine sum_congr rfl fun k hk => ?_
    have hγ : κ k = (γ : C) := by
      rw [← (mem_filter.mp hk).2]
      rfl
    rw [hγ]
    ring
  have hg := linearIndependent_iff'.mp hlin s g hcomb (φ k₀) (mem_image_of_mem φ (mem_univ k₀))
  rw [← hg]
  refine (sum_congr ?_ fun _ _ => rfl)
  ext k
  simp only [mem_filter, mem_univ, true_and, φ, Set.rangeFactorization, Subtype.ext_iff]

/-- Isolation at a finite set of places. Suppose that at every place `p` the functions
`e p γ`, for the labels `γ = κ p k` that occur, are linearly independent, and that
`∑ k, a k · ∏_{p ∈ P} t p k · e p (κ p k) (x p) = 0` for every family of tests `x`. Then for
every `k₀`, the sum of `a k · ∏_{p ∈ P} t p k` over the indices `k` with `κ p k = κ p k₀` for
every `p ∈ P` is zero. -/
theorem sum_productLabelFibre_eq_zero {K W : Type*} [Fintype K] [DecidableEq W]
    {X C : W → Type*} [∀ p, DecidableEq (C p)]
    (κ : (p : W) → K → C p) (e : (p : W) → C p → X p → ℂ) (t : (p : W) → K → ℂ)
    (hlin : ∀ p, LinearIndependent ℂ (fun γ : Set.range (κ p) => e p γ))
    (P : Finset W) (a : K → ℂ)
    (hsum : ∀ x : (p : W) → X p,
      ∑ k, a k * ∏ p ∈ P, t p k * e p (κ p k) (x p) = 0)
    (k₀ : K) :
    ∑ k with ∀ p ∈ P, κ p k = κ p k₀, a k * ∏ p ∈ P, t p k = 0 := by
  classical
  -- every test space is nonempty: some label function is nonzero
  have hX : ∀ p, Nonempty (X p) := by
    intro p
    have hne : e p (κ p k₀) ≠ 0 := (hlin p).ne_zero ⟨κ p k₀, k₀, rfl⟩
    by_contra hempty
    exact hne (funext fun x => (hempty ⟨x⟩).elim)
  induction P using Finset.induction_on generalizing a with
  | empty =>
    have h0 := hsum (fun p => Classical.choice (hX p))
    simpa using h0
  | @insert p P hp ih =>
    let a' : K → ℂ := fun k => if κ p k = κ p k₀ then a k * t p k else 0
    have hsum' : ∀ y : (q : W) → X q,
        ∑ k, a' k * ∏ q ∈ P, t q k * e q (κ q k) (y q) = 0 := by
      intro y
      have h1 := sum_labelFibre_eq_zero (κ p) (e p) (fun k => a k * t p k)
        (fun k (y : (q : W) → X q) => ∏ q ∈ P, t q k * e q (κ q k) (y q)) (hlin p)
        (fun x y => by
          have h := hsum (Function.update y p x)
          rw [← h]
          refine sum_congr rfl fun k _ => ?_
          rw [prod_insert hp, Function.update_self]
          have hrest : ∏ q ∈ P, t q k * e q (κ q k) (Function.update y p x q) =
              ∏ q ∈ P, t q k * e q (κ q k) (y q) := by
            refine prod_congr rfl fun q hq => ?_
            rw [Function.update_of_ne (by rintro rfl; exact hp hq)]
          rw [hrest]
          ring) k₀ y
      rw [← h1, sum_filter]
      refine sum_congr rfl fun k _ => ?_
      simp only [a']
      split_ifs <;> simp
    have h2 := ih a' hsum'
    rw [← h2, sum_filter, sum_filter]
    refine sum_congr rfl fun k _ => ?_
    simp only [a', forall_mem_insert, prod_insert hp]
    by_cases hpk : κ p k = κ p k₀ <;> by_cases hPk : ∀ q ∈ P, κ q k = κ q k₀ <;>
      simp [hpk, hPk, mul_assoc]

open Classical in
/-- Isolation at a finite set of places and at one further place through central characters.
At the places of `P` the hypotheses are those of `sum_productLabelFibre_eq_zero`, with all
weights `1`. At the further place, each `k` carries a multiplicative character `ω k` of a
monoid `Z` (the scalars, acting through central translates of one fixed test). If
`∑ k, a k · ω k z · ∏_{p ∈ P} e p (κ p k) (x p) = 0` for all `z` and all tests `x`, then the
coefficients `a k` over the indices with the labels and the character of `k₀` have sum zero.
The characters are linearly independent by Dedekind's lemma (`linearIndependent_monoidHom`). -/
theorem sum_centralProductLabelFibre_eq_zero {K W Z : Type*} [Fintype K] [DecidableEq W]
    [MulOneClass Z] {X C : W → Type*} [∀ p, DecidableEq (C p)]
    (κ : (p : W) → K → C p) (e : (p : W) → C p → X p → ℂ)
    (hlin : ∀ p, LinearIndependent ℂ (fun γ : Set.range (κ p) => e p γ))
    (P : Finset W) (ω : K → Z →* ℂ) (a : K → ℂ)
    (hsum : ∀ (z : Z) (x : (p : W) → X p),
      ∑ k, a k * ω k z * ∏ p ∈ P, e p (κ p k) (x p) = 0)
    (k₀ : K) :
    ∑ k with (∀ p ∈ P, κ p k = κ p k₀) ∧ ω k = ω k₀, a k = 0 := by
  classical
  have hlinω : LinearIndependent ℂ (fun γ : Set.range ω => ((γ : Z →* ℂ) : Z → ℂ)) :=
    (linearIndependent_monoidHom Z ℂ).comp Subtype.val Subtype.val_injective
  have h1 : ∀ y : (p : W) → X p,
      ∑ k with ω k = ω k₀, a k * ∏ p ∈ P, e p (κ p k) (y p) = 0 :=
    fun y => sum_labelFibre_eq_zero ω (fun f z => f z) a
      (fun k (y : (p : W) → X p) => ∏ p ∈ P, e p (κ p k) (y p)) hlinω hsum k₀ y
  let a' : K → ℂ := fun k => if ω k = ω k₀ then a k else 0
  have h2 := sum_productLabelFibre_eq_zero κ e (fun _ _ => 1) hlin P a' (fun x => by
    rw [← h1 x, sum_filter]
    refine sum_congr rfl fun k _ => ?_
    simp only [a', one_mul]
    split_ifs <;> simp) k₀
  rw [← h2, sum_filter, sum_filter]
  refine sum_congr rfl fun k _ => ?_
  simp only [a', prod_const_one, mul_one]
  by_cases hω : ω k = ω k₀ <;> by_cases hP : ∀ p ∈ P, κ p k = κ p k₀ <;> simp [hω, hP]

open Classical in
/-- Isolation for two families. Let `K₁`, `K₂` be finite. At each place `p` of a finite set
`P`, the members of both families carry labels `θ₁ p k`, `θ₂ p k` with attached functions
`e p γ` on a set `X p` of tests, and the functions of the labels that occur are linearly
independent. At one further place the members carry characters `ω₁ k`, `ω₂ k` of a monoid `Z`
and weights `b₁ k`, `b₂ k`. If `∑ k, a₁ k · ω₁ k z · b₁ k · ∏_{p ∈ P} e p (θ₁ p k) (x p)` equals
the same expression for the second family for all `z` and `x`, then for every `k₀ ∈ K₁` the
sums of `a₁ k · b₁ k` and of `a₂ k · b₂ k` over the members with the labels and the character of
`k₀` agree. -/
theorem sum_twoFamilyLabelFibre_eq {K₁ K₂ W Z : Type*} [Fintype K₁] [Fintype K₂]
    [DecidableEq W] [MulOneClass Z] {X C : W → Type*}
    (θ₁ : (p : W) → K₁ → C p) (θ₂ : (p : W) → K₂ → C p) (e : (p : W) → C p → X p → ℂ)
    (hlin : ∀ p, LinearIndependent ℂ
      (fun γ : Set.range (Sum.elim (θ₁ p) (θ₂ p)) => e p γ))
    (P : Finset W) (ω₁ : K₁ → Z →* ℂ) (ω₂ : K₂ → Z →* ℂ) (a₁ b₁ : K₁ → ℂ) (a₂ b₂ : K₂ → ℂ)
    (hsum : ∀ (z : Z) (x : (p : W) → X p),
      ∑ k, a₁ k * (ω₁ k z * b₁ k) * ∏ p ∈ P, e p (θ₁ p k) (x p) =
        ∑ k, a₂ k * (ω₂ k z * b₂ k) * ∏ p ∈ P, e p (θ₂ p k) (x p))
    (k₀ : K₁) :
    ∑ k with (∀ p ∈ P, θ₁ p k = θ₁ p k₀) ∧ ω₁ k = ω₁ k₀, a₁ k * b₁ k =
      ∑ k with (∀ p ∈ P, θ₂ p k = θ₁ p k₀) ∧ ω₂ k = ω₁ k₀, a₂ k * b₂ k := by
  have h := sum_centralProductLabelFibre_eq_zero (K := K₁ ⊕ K₂)
    (fun p => Sum.elim (θ₁ p) (θ₂ p)) e hlin P (Sum.elim ω₁ ω₂)
    (Sum.elim (fun k => a₁ k * b₁ k) (fun k => -(a₂ k * b₂ k)))
    (fun z x => by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← sub_eq_zero.mpr (hsum z x), sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun k _ => by ring
      · exact Finset.sum_congr rfl fun k _ => by ring) (Sum.inl k₀)
  rw [Finset.sum_filter, Fintype.sum_sum_type] at h
  rw [Finset.sum_filter, Finset.sum_filter, ← sub_eq_zero]
  refine Eq.trans ?_ h
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ =>
    (apply_ite Neg.neg _ _ _).trans (if_congr Iff.rfl rfl neg_zero)

end Langlands.TraceFormula
