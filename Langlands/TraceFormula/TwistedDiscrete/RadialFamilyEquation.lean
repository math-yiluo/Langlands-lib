import Langlands.TraceFormula.TwistedDiscrete.RadialExpansionEquation
import Langlands.Analysis.FiniteExponentialPolynomialSamples

/-! # Recovering the radial equation in a subspace of functions -/

noncomputable section
set_option autoImplicit false
open Polynomial Filter
open Langlands.Analysis

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {J A : Type*} [Fintype J] {V : Submodule ℂ (A → ℂ)}
  {r : J → ℂ} {n : ℕ} {u : ℝ → V}

/-- The rates and the degree bound are common to all evaluations. The polynomials
at different points are initially unrelated. -/
def HasRadialFamily (r : J → ℂ) (n : ℕ) (u : ℝ → V) : Prop :=
  Function.Injective r ∧ ∀ g : A, ∃ p : J → ℂ[X], (∀ j, (p j).natDegree ≤ n) ∧
    ∀ t : ℝ, (u t).val g = expPolynomial Finset.univ (-r) p t

/-- One finite set of evaluations in time suffices to recover every coefficient
inside the span of the original functions. -/
theorem HasRadialFamily.exists_coefficients (h : HasRadialFamily r n u) :
    ∃ b : J → ℕ → V, (∀ j k, b j k ∈ Submodule.span ℂ (Set.range u)) ∧
      (∀ j k, n < k → b j k = 0) ∧ ∀ t : ℝ, u t =
        ∑ j, Complex.exp (-r j * t) • ∑ k ∈ Finset.range (n + 1), ((t : ℂ) ^ k / k.factorial) • b j k := by
  classical
  choose p hp hu using h.2
  obtain ⟨S, read, hread⟩ := finiteExponentialPolynomialSamples (-r) n
    (fun _ _ he => h.1 (neg_injective he))
  let w (j : J) (k : Fin (n + 1)) (a : S) := read (fun v => if a = v then 1 else 0) j k
  let c (j : J) (k : Fin (n + 1)) := ∑ a : S, w j k a • u a.val
  have he (j : J) (k : Fin (n + 1)) (g : A) : (c j k).val g = (p g j).coeff k.val := by
    let L : (S → ℂ) →ₗ[ℂ] ℂ :=
      (LinearMap.proj k : (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ).comp ((LinearMap.proj j).comp read)
    let v (a : S) := (u a.val).val g
    have hv : v = fun a : S => ∑ i, (p g i).eval (a.val : ℂ) * Complex.exp ((-r) i * a.val) := by
      funext a
      rw [show v a = (u a.val).val g by rfl, hu, expPolynomial]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (a.val : ℂ), mul_comm]
    have hr : L v = (p g j).coeff k.val := by
      rw [hv]
      exact hread _ (hp g) j k
    rw [← hr, LinearMap.pi_apply_eq_sum_univ L v]
    simp only [c, w, L, v, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, LinearMap.comp_apply, LinearMap.proj_apply,
      mul_comm]
  let b (j : J) (k : ℕ) := if hk : k < n + 1 then (k.factorial : ℂ) • c j ⟨k, hk⟩ else 0
  refine ⟨b, ?_, ?_, ?_⟩
  · intro j k
    let W := Submodule.span ℂ (Set.range u)
    dsimp only [b]
    split_ifs
    · exact W.smul_mem _ (W.sum_mem fun a _ => W.smul_mem _ (Submodule.subset_span ⟨a.val, rfl⟩))
    · exact W.zero_mem
  · intro j k hk
    exact dite_eq_right (Nat.not_lt.mpr hk)
  · intro t
    apply Subtype.ext
    funext g
    rw [hu, expPolynomial]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (t : ℂ), eval_eq_sum_range' (Nat.lt_succ_of_le (hp g j))]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    dsimp only [b]
    rw [dite_eq_left (Finset.mem_range.mp hk), Submodule.coe_smul_of_tower, Pi.smul_apply,
      smul_eq_mul, he]
    have hfac : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    simp only
    field_simp

/-- Any linear operator on the subspace can be applied termwise. Its values need
not lie back in the subspace. -/
theorem radialExpansion_map {b : J → ℕ → V} (h : ∀ t : ℝ, u t =
    ∑ j, Complex.exp (-r j * t) • ∑ k ∈ Finset.range (n + 1), ((t : ℂ) ^ k / k.factorial) • b j k)
    (L : V →ₗ[ℂ] (A → ℂ)) (g : A) :
    (fun t => L (u t) g) = radialExpansion r (fun _ => n) (fun j k => L (b j k) g) := by
  funext t
  rw [h]
  simp only [radialExpansion, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- A pointwise equation on the family determines a recurrence between functions
in its span. The time from which the equation holds may depend on the point. -/
theorem HasRadialFamily.exists_recurrence (h : HasRadialFamily r n u)
    (L : V →ₗ[ℂ] (A → ℂ)) {s : ℂ}
    (he : ∀ g : A, ∀ᶠ t in atTop, L (u t) g =
      s * (u t).val g + deriv (deriv (fun a => (u a).val g)) t) :
    ∃ b : J → ℕ → V, (∀ j k, b j k ∈ Submodule.span ℂ (Set.range u)) ∧
      (∀ j k, n < k → b j k = 0) ∧
      (∀ g, (fun t => (u t).val g) = radialExpansion r (fun _ => n) (fun j k => (b j k).val g)) ∧
      ∀ j k, L (b j k) = (s + r j ^ 2) • (b j k).val -
        (2 * r j) • (b j (k + 1)).val + (b j (k + 2)).val := by
  obtain ⟨b, hb, hn, hu⟩ := h.exists_coefficients
  have hv := radialExpansion_map hu V.subtype
  simp only [Submodule.subtype_apply] at hv
  refine ⟨b, hb, hn, hv, ?_⟩
  intro j k
  funext g
  have he' : ∀ᶠ t in atTop, radialExpansion r (fun _ => n) (fun i l => L (b i l) g) t =
      s * radialExpansion r (fun _ => n) (fun i l => (b i l).val g) t +
      deriv (deriv (radialExpansion r (fun _ => n) (fun i l => (b i l).val g))) t := by
    rw [← radialExpansion_map hu L g, ← hv g]
    exact he g
  exact radialExpansion.recurrence h.1 (fun i l hl => by rw [hn i l hl, map_zero]; rfl)
    (fun i l hl => by rw [hn i l hl]; rfl) he' j k

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
