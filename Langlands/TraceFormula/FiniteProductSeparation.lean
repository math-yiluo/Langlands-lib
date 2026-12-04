import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Set.Insert
import Mathlib.LinearAlgebra.Dual.Defs

/-! # Separation of finite sums of products of separating linear functionals

At each place `p` of a finite set `Ps`, let `λ i p` (`i` in a finite set `K`) and `λ₀ p` be linear
functionals on a complex vector space `V p`, and let `Allowed p ⊆ V p` be a set of test vectors.
Assume that at each place any finitely many pairwise distinct functionals among the `λ i p` and
`λ₀ p` stay linearly independent on `Allowed p` (`IsSeparatingOn`). If
`∑_{i ∈ K} c i ∏_{p ∈ Ps} λ i p (f p) = C ∏_{p ∈ Ps} λ₀ p (f p)` for all allowed `f`, then the
coefficients `c i` with `λ i p = λ₀ p` at every place sum to `C`
(`sum_filter_eq_of_product_identity`).

For distribution characters of irreducible admissible representations, separation on all test
functions is linear independence of characters of pairwise inequivalent representations; on a
smaller set of test functions it combines this with an extension argument.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.TraceFormula

open scoped BigOperators Classical

universe uV uι uP

/-- The functionals in `F` separate on the vectors in `Allowed`: a finite linear combination of
pairwise distinct members of `F` vanishing on `Allowed` has zero coefficients. -/
def IsSeparatingOn {V : Type uV} [AddCommGroup V] [Module ℂ V] (F : Set (V →ₗ[ℂ] ℂ))
    (Allowed : Set V) : Prop :=
  ∀ (Λ : Finset (V →ₗ[ℂ] ℂ)) (d : (V →ₗ[ℂ] ℂ) → ℂ), (∀ μ ∈ Λ, μ ∈ F) →
    (∀ v ∈ Allowed, ∑ μ ∈ Λ, d μ * μ v = 0) → ∀ μ ∈ Λ, d μ = 0

theorem IsSeparatingOn.mono {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {F F' : Set (V →ₗ[ℂ] ℂ)} {Allowed : Set V}
    (h : IsSeparatingOn F Allowed) (hFF' : F' ⊆ F) : IsSeparatingOn F' Allowed :=
  fun Λ d hΛ => h Λ d (fun μ hμ => hFF' (hΛ μ hμ))

/-- One place: if `∑_{i ∈ K} g i λ i = C λ₀` on `Allowed`, with the functionals separating, then
the coefficients `g i` with `λ i = λ₀` sum to `C`. -/
theorem sum_filter_eq_of_identity {V : Type uV} [AddCommGroup V] [Module ℂ V] {ι : Type uι}
    (K : Finset ι) (g : ι → ℂ) (χ : ι → V →ₗ[ℂ] ℂ) (χ₀ : V →ₗ[ℂ] ℂ) (C : ℂ) (Allowed : Set V)
    (hsep : IsSeparatingOn (insert χ₀ (Set.range χ)) Allowed)
    (hid : ∀ v ∈ Allowed, ∑ i ∈ K, g i * χ i v = C * χ₀ v) :
    ∑ i ∈ K with χ i = χ₀, g i = C := by
  classical
  let Λ : Finset (V →ₗ[ℂ] ℂ) := insert χ₀ (K.image χ)
  let d : (V →ₗ[ℂ] ℂ) → ℂ := fun μ => (∑ i ∈ K with χ i = μ, g i) - if μ = χ₀ then C else 0
  have hΛ : ∀ μ ∈ Λ, μ ∈ insert χ₀ (Set.range χ) := by
    intro μ hμ
    rcases Finset.mem_insert.1 hμ with h | h
    · exact Set.mem_insert_iff.mpr (Or.inl h)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
  have hzero : ∀ v ∈ Allowed, ∑ μ ∈ Λ, d μ * μ v = 0 := by
    intro v hv
    have hfib : ∑ μ ∈ Λ, (∑ i ∈ K with χ i = μ, g i) * μ v = ∑ i ∈ K, g i * χ i v := by
      have hmaps : ∀ i ∈ K, χ i ∈ Λ := fun i hi =>
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem χ hi)
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(Finset.mem_filter.1 hi).2]
    have hC : ∑ μ ∈ Λ, (if μ = χ₀ then C else 0) * μ v = C * χ₀ v := by
      rw [Finset.sum_eq_single χ₀]
      · rw [ite_eq_left rfl]
      · intro μ _ hμ
        rw [ite_eq_right hμ, zero_mul]
      · intro h
        exact absurd (Finset.mem_insert_self χ₀ _) h
    simp only [d, sub_mul, Finset.sum_sub_distrib, hfib, hC, hid v hv, sub_self]
  have h0 := hsep Λ d hΛ hzero χ₀ (Finset.mem_insert_self χ₀ _)
  simpa only [d, ite_true, sub_eq_zero] using h0

/-- Several places: if `∑_{i ∈ K} c i ∏_{p ∈ Ps} λ i p (f p) = C ∏_{p ∈ Ps} λ₀ p (f p)` for all
allowed `f`, with separating functionals at every place, then the coefficients `c i` with
`λ i p = λ₀ p` at every place of `Ps` sum to `C`. -/
theorem sum_filter_eq_of_product_identity {ι : Type uι} {P : Type uP} [DecidableEq P]
    {V : P → Type uV} [∀ p, AddCommGroup (V p)] [∀ p, Module ℂ (V p)]
    (χ : ι → (p : P) → V p →ₗ[ℂ] ℂ) (χ₀ : (p : P) → V p →ₗ[ℂ] ℂ)
    (Allowed : (p : P) → Set (V p)) (Ps : Finset P)
    (hsep : ∀ p ∈ Ps, IsSeparatingOn (insert (χ₀ p) (Set.range fun i => χ i p)) (Allowed p)) :
    ∀ (K : Finset ι) (c : ι → ℂ) (C : ℂ),
      (∀ f : (p : P) → V p, (∀ p ∈ Ps, f p ∈ Allowed p) →
        ∑ i ∈ K, c i * ∏ p ∈ Ps, χ i p (f p) = C * ∏ p ∈ Ps, χ₀ p (f p)) →
      ∑ i ∈ K with ∀ p ∈ Ps, χ i p = χ₀ p, c i = C := by
  classical
  induction Ps using Finset.induction_on with
  | empty =>
    intro K c C hid
    have h := hid (fun _ => 0) (fun p hp => absurd hp (Finset.notMem_empty p))
    simp only [Finset.prod_empty, mul_one] at h
    simpa using h
  | @insert p Ps hp ih =>
    intro K c C hid
    have hsep' : ∀ q ∈ Ps, IsSeparatingOn (insert (χ₀ q) (Set.range fun i => χ i q))
        (Allowed q) := fun q hq => hsep q (Finset.mem_insert_of_mem hq)
    -- separate at `p`, keeping the other places fixed
    have hred : ∀ f : (q : P) → V q, (∀ q ∈ Ps, f q ∈ Allowed q) →
        ∑ i ∈ K with χ i p = χ₀ p, c i * ∏ q ∈ Ps, χ i q (f q) =
          C * ∏ q ∈ Ps, χ₀ q (f q) := by
      intro f hf
      refine sum_filter_eq_of_identity K (fun i => c i * ∏ q ∈ Ps, χ i q (f q))
        (fun i => χ i p) (χ₀ p) (C * ∏ q ∈ Ps, χ₀ q (f q)) (Allowed p)
        (hsep p (Finset.mem_insert_self p Ps)) ?_
      intro v hv
      let f' : (q : P) → V q := Function.update f p v
      have hf' : ∀ q ∈ insert p Ps, f' q ∈ Allowed q := by
        intro q hq
        by_cases hqp : q = p
        · subst hqp
          simpa [f'] using hv
        · have hq' : q ∈ Ps := (Finset.mem_insert.1 hq).resolve_left hqp
          simpa [f', Function.update_of_ne hqp] using hf q hq'
      have h := hid f' hf'
      have hprod : ∀ (μ : (q : P) → V q →ₗ[ℂ] ℂ),
          ∏ q ∈ insert p Ps, μ q (f' q) = μ p v * ∏ q ∈ Ps, μ q (f q) := by
        intro μ
        rw [Finset.prod_insert hp]
        congr 1
        · simp [f']
        · refine Finset.prod_congr rfl fun q hq => ?_
          have hqp : q ≠ p := fun h => hp (h ▸ hq)
          simp [f', Function.update_of_ne hqp]
      simp only [hprod] at h
      convert h using 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        ac_rfl
      · ac_rfl
    have h := ih hsep' (K.filter fun i => χ i p = χ₀ p) c C hred
    rw [Finset.filter_filter] at h
    rw [← h]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hi, hall⟩
      exact ⟨hi, hall p (Or.inl rfl), fun q hq => hall q (Or.inr hq)⟩
    · rintro ⟨hi, hp', hall⟩
      refine ⟨hi, ?_⟩
      rintro q (rfl | hq)
      · exact hp'
      · exact hall q hq

end Langlands.TraceFormula
