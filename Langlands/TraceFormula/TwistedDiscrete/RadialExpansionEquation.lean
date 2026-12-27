import Langlands.Analysis.BoundedExponentialPolynomial
import Langlands.Analysis.ExponentialPolynomialSeriesUniqueness
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Recovering radial coefficients from the differential equation on a half-line -/

noncomputable section
set_option autoImplicit false
open Polynomial Filter
open Langlands.Analysis

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {J : Type*}

/-- Acting on the polynomial part after removing the factor `exp (-r*t)`. -/
def radialDerivative (r : ℂ) (p : ℂ[X]) : ℂ[X] := derivative p - C r * p

/-- The coefficient with respect to `t^k / k!`. -/
def factorialCoeff (p : ℂ[X]) (k : ℕ) : ℂ := p.coeff k * k.factorial

/-- Package a finite list of factorial coefficients as a polynomial. -/
def radialPolynomial (N : ℕ) (b : ℕ → ℂ) : ℂ[X] :=
  ∑ k ∈ Finset.range (N + 1), monomial k (b k / k.factorial)

theorem factorialCoeff_radialPolynomial {N : ℕ} {b : ℕ → ℂ}
    (hb : ∀ k, N < k → b k = 0) (k : ℕ) : factorialCoeff (radialPolynomial N b) k = b k := by
  rw [factorialCoeff, radialPolynomial, finsetSum_coeff]
  by_cases hk : k ≤ N
  · rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))]
    · rw [coeff_monomial_same, div_mul_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero k)]
    · exact fun j _ hj => coeff_monomial_of_ne _ (Ne.symm hj)
  · rw [Finset.sum_eq_zero, zero_mul, hb k (lt_of_not_ge hk)]
    intro j hj
    exact coeff_monomial_of_ne _ (by have := Finset.mem_range.mp hj; omega)

theorem eval_radialPolynomial (N : ℕ) (b : ℕ → ℂ) (t : ℂ) :
    (radialPolynomial N b).eval t = ∑ k ∈ Finset.range (N + 1), t ^ k / k.factorial * b k := by
  rw [radialPolynomial, eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_monomial]
  ring

theorem factorialCoeff_radialDerivative (r : ℂ) (p : ℂ[X]) (k : ℕ) :
    factorialCoeff (radialDerivative r p) k = factorialCoeff p (k + 1) - r * factorialCoeff p k := by
  simp only [factorialCoeff, radialDerivative, coeff_sub, coeff_C_mul, coeff_derivative,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  ring

theorem deriv_radialExpansion (S : Finset J) (r : J → ℂ) (p : J → ℂ[X]) :
    deriv (expPolynomial S (-r) p) =
      expPolynomial S (-r) (fun j => radialDerivative (r j) (p j)) := by
  funext t
  apply HasDerivAt.deriv
  unfold expPolynomial
  refine HasDerivAt.fun_sum (fun j _ => ?_)
  have h := ((hasDerivAt_id' (t : ℂ)).mul_const (-r j)).cexp.mul ((p j).hasDerivAt (t : ℂ))
  refine h.comp_ofReal.congr_deriv ?_
  simp only [Pi.neg_apply, radialDerivative, eval_sub, eval_mul, eval_C]
  ring

variable [Fintype J]

theorem radialExpansion_unique {r : J → ℂ} (hr : Function.Injective r) {p : J → ℂ[X]}
    (h : ∀ᶠ t in atTop, expPolynomial Finset.univ (-r) p t = 0) (j : J) : p j = 0 := by
  classical
  let d := Finset.univ.sup (fun j => (p j).natDegree)
  refine eq_zero_of_eventually_hasSum_exponentialPolynomial_zero p (-r) d
    (fun _ => Set.toFinite _) (fun i _ j _ h => hr (neg_injective h))
    (fun i => Finset.le_sup (f := fun j => (p j).natDegree) (Finset.mem_univ i)) ?_ j
  filter_upwards [h] with t ht
  refine ⟨(hasSum_fintype _).summable, ?_⟩
  rw [← ht, expPolynomial]
  convert hasSum_fintype _ using 1
  exact Finset.sum_congr rfl (fun i _ => by rw [mul_comm (t : ℂ), mul_comm])

/-- An equation between the two expansions for all sufficiently large times
forces the elliptic recurrence at every degree and rate. -/
theorem radialExpansion_coefficients {r : J → ℂ} (hr : Function.Injective r)
    (s : ℂ) (a b : J → ℂ[X])
    (h : ∀ᶠ t in atTop, expPolynomial Finset.univ (-r) a t =
      s * expPolynomial Finset.univ (-r) b t + deriv (deriv (expPolynomial Finset.univ (-r) b)) t)
    (j : J) (k : ℕ) :
    factorialCoeff (a j) k = (s + r j ^ 2) * factorialCoeff (b j) k -
      2 * r j * factorialCoeff (b j) (k + 1) + factorialCoeff (b j) (k + 2) := by
  let p (i : J) := a i - (C s * b i + radialDerivative (r i) (radialDerivative (r i) (b i)))
  have hz : p j = 0 := by
    apply radialExpansion_unique hr
    filter_upwards [h] with t ht
    rw [deriv_radialExpansion, deriv_radialExpansion] at ht
    rw [← sub_eq_zero] at ht
    simp only [p, expPolynomial, eval_sub, eval_add, eval_mul, eval_C, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [expPolynomial, Finset.mul_sum] at ht
    simpa only [mul_left_comm s] using ht
  have he := sub_eq_zero.mp hz
  rw [he]
  have hlin (x y : ℂ[X]) : factorialCoeff (C s * x + y) k =
      s * factorialCoeff x k + factorialCoeff y k := by
    simp only [factorialCoeff, coeff_add, coeff_C_mul]
    ring
  rw [hlin, factorialCoeff_radialDerivative, factorialCoeff_radialDerivative,
    factorialCoeff_radialDerivative]
  ring

/-- Finite exponential expansion written in the factorial basis. -/
def radialExpansion (r : J → ℂ) (N : J → ℕ) (b : J → ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ j, Complex.exp (-r j * t) * ∑ k ∈ Finset.range (N j + 1), (t : ℂ) ^ k / k.factorial * b j k

theorem radialExpansion_eq (r : J → ℂ) (N : J → ℕ) (b : J → ℕ → ℂ) :
    radialExpansion r N b = expPolynomial Finset.univ (-r) (fun j => radialPolynomial (N j) (b j)) := by
  funext t
  unfold radialExpansion expPolynomial
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.neg_apply, mul_comm (-r j), eval_radialPolynomial]

/-- Comparison for finite expansions whose coefficients are extended by zero. -/
theorem radialExpansion.recurrence {r : J → ℂ} (hr : Function.Injective r)
    {s : ℂ} {N : J → ℕ} {a b : J → ℕ → ℂ}
    (ha : ∀ j k, N j < k → a j k = 0) (hb : ∀ j k, N j < k → b j k = 0)
    (h : ∀ᶠ t in atTop, radialExpansion r N a t =
      s * radialExpansion r N b t + deriv (deriv (radialExpansion r N b)) t)
    (j : J) (k : ℕ) :
    a j k = (s + r j ^ 2) * b j k - 2 * r j * b j (k + 1) + b j (k + 2) := by
  rw [radialExpansion_eq, radialExpansion_eq] at h
  simpa only [factorialCoeff_radialPolynomial (ha j), factorialCoeff_radialPolynomial (hb j)]
    using radialExpansion_coefficients hr s _ _ h j k

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
