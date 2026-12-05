import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-! # Fibre polynomials of a polynomial in `X 0, …, X n` -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Topology.SemialgebraicTriangulation.Cylindrical

open MvPolynomial Polynomial

variable {n : ℕ}

/-- Specialization at `x` of a polynomial whose coefficients are polynomials in the `n` base
variables. -/
abbrev spec (x : Fin n → ℝ) (P : (MvPolynomial (Fin n) ℝ)[X]) : ℝ[X] :=
  P.map (MvPolynomial.eval x)

/-- The fibre polynomial of `q` over the base point `x`: the polynomial in `X 0` obtained by
specializing the other variables at `x`. -/
abbrev fib (x : Fin n → ℝ) (q : MvPolynomial (Fin (n + 1)) ℝ) : ℝ[X] :=
  spec x (finSuccEquiv ℝ n q)

lemma eval_cons_eq_eval_fib (x : Fin n → ℝ) (t : ℝ) (q : MvPolynomial (Fin (n + 1)) ℝ) :
    MvPolynomial.eval (Fin.cons t x : Fin (n + 1) → ℝ) q = (fib x q).eval t :=
  eval_eq_eval_mv_eval' x t q

lemma finSuccEquiv_pderiv_zero (q : MvPolynomial (Fin (n + 1)) ℝ) :
    finSuccEquiv ℝ n (pderiv 0 q) = derivative (finSuccEquiv ℝ n q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
      derivative_mul, hp]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [finSuccEquiv_X_zero, pderiv_X]
      ring
    · simp [pderiv_X, finSuccEquiv_X_succ, Fin.succ_ne_zero, mul_comm]

lemma fib_pderiv (x : Fin n → ℝ) (q : MvPolynomial (Fin (n + 1)) ℝ) :
    fib x (pderiv 0 q) = derivative (fib x q) := by
  rw [fib, finSuccEquiv_pderiv_zero, spec, derivative_map]

lemma fib_iterate_pderiv (x : Fin n → ℝ) (k : ℕ) (q : MvPolynomial (Fin (n + 1)) ℝ) :
    fib x ((⇑(pderiv 0))^[k] q) = derivative^[k] (fib x q) := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, fib_pderiv]

lemma fib_prod (x : Fin n → ℝ) (Q : Finset (MvPolynomial (Fin (n + 1)) ℝ)) :
    fib x (∏ q ∈ Q, q) = ∏ q ∈ Q, fib x q := by
  simp [fib, spec, map_prod, Polynomial.map_prod]

/-- A polynomial with coefficients in `MvPolynomial (Fin n) ℝ` whose leading coefficient is a
nonzero constant. -/
def LcConst (P : (MvPolynomial (Fin n) ℝ)[X]) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ P.leadingCoeff = MvPolynomial.C c

lemma LcConst.mul {P R : (MvPolynomial (Fin n) ℝ)[X]} (hP : LcConst P) (hR : LcConst R) :
    LcConst (P * R) := by
  obtain ⟨c, hc, hPc⟩ := hP
  obtain ⟨d, hd, hRd⟩ := hR
  exact ⟨c * d, mul_ne_zero hc hd, by rw [leadingCoeff_mul, hPc, hRd, map_mul]⟩

lemma lcConst_one : LcConst (1 : (MvPolynomial (Fin n) ℝ)[X]) :=
  ⟨1, one_ne_zero, by simp⟩

lemma lcConst_prod {ι : Type*} (s : Finset ι) (P : ι → (MvPolynomial (Fin n) ℝ)[X])
    (h : ∀ i ∈ s, LcConst (P i)) : LcConst (∏ i ∈ s, P i) :=
  Finset.prod_induction _ _ (fun _ _ ha hb => ha.mul hb) lcConst_one h

lemma LcConst.lc_spec_ne_zero {P : (MvPolynomial (Fin n) ℝ)[X]} (hP : LcConst P)
    (x : Fin n → ℝ) : MvPolynomial.eval x P.leadingCoeff ≠ 0 := by
  obtain ⟨c, hc, h⟩ := hP
  rw [h, MvPolynomial.eval_C]
  exact hc

lemma LcConst.natDegree_spec {P : (MvPolynomial (Fin n) ℝ)[X]} (hP : LcConst P)
    (x : Fin n → ℝ) : (spec x P).natDegree = P.natDegree :=
  natDegree_map_of_leadingCoeff_ne_zero _ (hP.lc_spec_ne_zero x)

lemma leadingCoeff_spec {P : (MvPolynomial (Fin n) ℝ)[X]} {c : ℝ}
    (h : P.leadingCoeff = MvPolynomial.C c) (hc : c ≠ 0) (x : Fin n → ℝ) :
    (spec x P).leadingCoeff = c := by
  rw [spec, leadingCoeff_map_of_leadingCoeff_ne_zero _ (by rw [h, MvPolynomial.eval_C]; exact hc),
    h, MvPolynomial.eval_C]

lemma LcConst.spec_ne_zero {P : (MvPolynomial (Fin n) ℝ)[X]} (hP : LcConst P)
    (x : Fin n → ℝ) : spec x P ≠ 0 := by
  obtain ⟨c, hc, h⟩ := hP
  intro h0
  have := leadingCoeff_spec h hc x
  rw [h0, leadingCoeff_zero] at this
  exact hc this.symm

/-- Joint continuity of `(t, x) ↦ (spec x P).eval t`. -/
lemma continuous_eval_spec (P : (MvPolynomial (Fin n) ℝ)[X]) :
    Continuous fun p : ℝ × (Fin n → ℝ) => (spec p.2 P).eval p.1 := by
  simp only [spec, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  refine continuous_finsetSum _ fun i _ => ?_
  exact ((MvPolynomial.continuous_eval _).comp continuous_snd).mul (continuous_fst.pow _)

/-- Continuity of `x ↦ (spec x P)(α)` for the complexified specialization. -/
lemma continuous_evalC_spec (P : (MvPolynomial (Fin n) ℝ)[X]) (α : ℂ) :
    Continuous fun x : Fin n → ℝ => ((spec x P).map Complex.ofRealHom).eval α := by
  simp only [spec, Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  refine continuous_finsetSum _ fun i _ => ?_
  refine Continuous.mul ?_ continuous_const
  simp only [RingHom.coe_comp, Function.comp_apply, Complex.ofRealHom_eq_coe]
  exact Complex.continuous_ofReal.comp (MvPolynomial.continuous_eval _)

lemma continuous_eval_fib (q : MvPolynomial (Fin (n + 1)) ℝ) :
    Continuous fun p : ℝ × (Fin n → ℝ) => (fib p.2 q).eval p.1 :=
  continuous_eval_spec _

end Langlands.Topology.SemialgebraicTriangulation.Cylindrical
