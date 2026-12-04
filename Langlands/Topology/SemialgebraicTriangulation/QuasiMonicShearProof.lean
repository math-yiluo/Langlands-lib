import Langlands.Topology.SemialgebraicTriangulation.QuasiMonicShear
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # A shear makes finitely many nonzero real polynomials quasi-monic

This file proves `QuasiMonicShearStatement`, following the first paragraph of the proof of
Proposition 3.7 in M. Coste, *An introduction to semialgebraic geometry* (2002).

For a nonzero polynomial `p` of total degree `d`, let `h` be its homogeneous component of
degree `d`. After the shear with parameter `a` and `MvPolynomial.finSuccEquiv`, every
variable becomes a polynomial of degree at most one in `X 0` whose coefficient of `X 0` is
the constant `1` (for `X 0`) or `a j` (for `X (j + 1)`). Hence the sheared polynomial has
degree at most `d` in `X 0`, and its coefficient of `X 0 ^ d` is the constant
`h (1, a 0, …, a (n - 1))` (`natDegree_aeval_le_and_coeff`). The product of `X 0` and the
top components of the members of the family is a nonzero real polynomial, so it does not
vanish at some point `x`. Then `x 0 ≠ 0`, and by homogeneity the parameter
`a j = x (j + 1) / x 0` makes every coefficient `h (1, a)` nonzero. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Topology.SemialgebraicTriangulation

open MvPolynomial

section General

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ι σ : Type*}

/-- A product of powers of polynomials of degree at most one has degree at most the sum of
the exponents, and its coefficient in that degree is the product of the corresponding powers
of the coefficients of `X`. -/
theorem natDegree_prod_pow_le_and_coeff (g : ι → Polynomial S)
    (hg : ∀ i, (g i).natDegree ≤ 1) (e : ι → ℕ) (s : Finset ι) :
    (∏ i ∈ s, g i ^ e i).natDegree ≤ ∑ i ∈ s, e i ∧
      (∏ i ∈ s, g i ^ e i).coeff (∑ i ∈ s, e i) = ∏ i ∈ s, (g i).coeff 1 ^ e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hj' : (g j ^ e j).natDegree ≤ e j := by
      simpa using Polynomial.natDegree_pow_le_of_le (e j) (hg j)
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add hj' ih.1), ?_⟩
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hj' ih.1, ih.2]
    congr 1
    simpa using Polynomial.coeff_pow_of_natDegree_le (m := e j) (hg j)

/-- Substitute for each variable a polynomial of degree at most one whose coefficient of `X`
is the constant `c i`. The image of `p` has degree at most the total degree `d` of `p`, and
its coefficient of `X ^ d` is the value at `c` of the homogeneous component of degree `d`
of `p`. -/
theorem natDegree_aeval_le_and_coeff (g : σ → Polynomial S) (hg : ∀ i, (g i).natDegree ≤ 1)
    (c : σ → R) (hc : ∀ i, (g i).coeff 1 = algebraMap R S (c i)) (p : MvPolynomial σ R) :
    (aeval g p).natDegree ≤ p.totalDegree ∧
      (aeval g p).coeff p.totalDegree =
        algebraMap R S (eval c (homogeneousComponent p.totalDegree p)) := by
  classical
  have hle : ∀ m ∈ p.support, ∑ i ∈ m.support, m i ≤ p.totalDegree :=
    fun m hm => le_totalDegree hm
  rw [aeval_def, eval₂_eq]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_, ?_⟩
  · rw [Polynomial.algebraMap_apply]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((natDegree_prod_pow_le_and_coeff g hg m m.support).1.trans (hle m hm))
  · rw [Polynomial.finsetSum_coeff, homogeneousComponent_apply, map_sum, map_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨h1, h2⟩ := natDegree_prod_pow_le_and_coeff g hg m m.support
    rw [Polynomial.algebraMap_apply, Polynomial.coeff_C_mul]
    split_ifs with hdeg
    · rw [Finsupp.degree_apply] at hdeg
      rw [← hdeg, h2, eval_monomial, map_mul, Finsupp.prod, map_prod]
      simp only [hc, map_pow]
    · have hlt : (∏ i ∈ m.support, g i ^ m i).natDegree < p.totalDegree :=
        h1.trans_lt (lt_of_le_of_ne (hle m hm) (by rwa [Finsupp.degree_apply] at hdeg))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]

/-- Scaling the point of evaluation by `r` multiplies the value of a homogeneous component
of degree `k` by `r ^ k`. -/
theorem eval_smul_homogeneousComponent (k : ℕ) (p : MvPolynomial σ R) (r : R) (x : σ → R) :
    eval (r • x) (homogeneousComponent k p) = r ^ k * eval x (homogeneousComponent k p) := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i ∈ m.support, m i = k := by
    have hm' := mem_support_iff.mp hm
    rw [coeff_homogeneousComponent] at hm'
    split_ifs at hm' with h
    · exact h
    · exact absurd rfl hm'
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

/-- The homogeneous component of top degree of a nonzero polynomial is nonzero. -/
theorem homogeneousComponent_totalDegree_ne_zero {p : MvPolynomial σ R} (hp : p ≠ 0) :
    homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  have hne : p.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, support_eq_empty])
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup p.support hne fun s => s.sum fun _ e => e
  have hdeg : m.degree = p.totalDegree := by
    rw [totalDegree, hmax]
    rfl
  intro h0
  have h := congrArg (fun q : MvPolynomial σ R => q.coeff m) h0
  simp only [coeff_homogeneousComponent, hdeg, ite_true] at h
  exact mem_support_iff.mp hm (by simpa using h)

end General

section Shear

variable {n : ℕ}

/-- `finSuccEquiv` sends the constant `C r` to the constant polynomial `Polynomial.C (C r)`. -/
theorem finSuccEquiv_C_real (r : ℝ) :
    finSuccEquiv ℝ n (C r) = Polynomial.C (C r) := by
  simp [finSuccEquiv_apply]

/-- After `finSuccEquiv`, the shear is the substitution of the images of the variables. -/
theorem finSuccEquiv_shear (a : Fin n → ℝ) (p : MvPolynomial (Fin (n + 1)) ℝ) :
    finSuccEquiv ℝ n (shear a p) =
      aeval (fun i => finSuccEquiv ℝ n (shearVariables a i)) p :=
  comp_aeval_apply (shearVariables a) (finSuccEquiv ℝ n).toAlgHom p

/-- After `finSuccEquiv`, the substituted variable `shearVariables a i` has degree at most one
in `X 0`, and its coefficient of `X 0` is the constant `Fin.cons 1 a i`. -/
theorem finSuccEquiv_shearVariables (a : Fin n → ℝ) (i : Fin (n + 1)) :
    (finSuccEquiv ℝ n (shearVariables a i)).natDegree ≤ 1 ∧
      (finSuccEquiv ℝ n (shearVariables a i)).coeff 1 =
        algebraMap ℝ (MvPolynomial (Fin n) ℝ) ((Fin.cons 1 a : Fin (n + 1) → ℝ) i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [shearVariables, finSuccEquiv_X_zero]
  · have h : finSuccEquiv ℝ n (shearVariables a j.succ) =
        Polynomial.C (C (a j)) * Polynomial.X + Polynomial.C (X j) := by
      simp only [shearVariables, Fin.cons_succ, map_add, map_mul, finSuccEquiv_X_succ,
        finSuccEquiv_X_zero, finSuccEquiv_C_real]
      ring
    rw [h]
    exact ⟨Polynomial.natDegree_linear_le, by simp [MvPolynomial.algebraMap_eq]⟩

end Shear

/-- A shear makes every member of a finite family of nonzero real polynomials quasi-monic in
`X 0`. -/
theorem quasiMonicShear : QuasiMonicShearStatement := by
  intro n P hP
  classical
  have : Infinite ℝ := Infinite.of_injective ((↑) : ℕ → ℝ) Nat.cast_injective
  have hh : ∀ p ∈ P, homogeneousComponent p.totalDegree p ≠ 0 :=
    fun p hp => homogeneousComponent_totalDegree_ne_zero (hP p hp)
  obtain ⟨x, hx⟩ : ∃ x : Fin (n + 1) → ℝ,
      eval x (X 0 * ∏ p ∈ P, homogeneousComponent p.totalDegree p) ≠ 0 := by
    by_contra! hcon
    have h0 : X 0 * ∏ p ∈ P, homogeneousComponent p.totalDegree p = 0 :=
      MvPolynomial.funext fun x => by simpa using hcon x
    exact mul_ne_zero (X_ne_zero 0) (Finset.prod_ne_zero_iff.mpr hh) h0
  rw [map_mul, eval_X, map_prod] at hx
  have hx0 : x 0 ≠ 0 := left_ne_zero_of_mul hx
  have hxp : ∀ p ∈ P, eval x (homogeneousComponent p.totalDegree p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx)
  set a : Fin n → ℝ := fun j => (x 0)⁻¹ * x j.succ with ha
  have hcons : (Fin.cons 1 a : Fin (n + 1) → ℝ) = (x 0)⁻¹ • x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [hx0]
    · simp [ha]
  refine ⟨a, fun p hp => ?_⟩
  -- the coefficient `h (1, a)` is `(x 0)⁻¹ ^ d * h x`, which is nonzero
  have hc0 : eval (Fin.cons 1 a : Fin (n + 1) → ℝ) (homogeneousComponent p.totalDegree p) ≠ 0 := by
    rw [hcons, eval_smul_homogeneousComponent]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hx0)) (hxp p hp)
  refine ⟨_, hc0, ?_⟩
  obtain ⟨hdeg, hcoeff⟩ := natDegree_aeval_le_and_coeff
    (fun i => finSuccEquiv ℝ n (shearVariables a i))
    (fun i => (finSuccEquiv_shearVariables a i).1) (Fin.cons 1 a : Fin (n + 1) → ℝ)
    (fun i => (finSuccEquiv_shearVariables a i).2) p
  have hne : (aeval (fun i => finSuccEquiv ℝ n (shearVariables a i)) p).coeff
      p.totalDegree ≠ 0 := by
    rw [hcoeff, MvPolynomial.algebraMap_eq]
    exact fun h => hc0 (C_injective _ _ (h.trans C_0.symm))
  rw [finSuccEquiv_shear, Polynomial.leadingCoeff,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdeg hne, hcoeff, MvPolynomial.algebraMap_eq]

end Langlands.Topology.SemialgebraicTriangulation
