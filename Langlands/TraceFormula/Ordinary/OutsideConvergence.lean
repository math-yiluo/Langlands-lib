import Langlands.TraceFormula.Ordinary.OutsideReference
import Langlands.Global.Factors.HeckeEulerProduct
import Langlands.Galois.UnitaryNormalization
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Data.Multiset.Fintype

/-! # Convergence from a uniform bound for the unramified eigenvalues -/

noncomputable section
set_option autoImplicit false
open Classical Polynomial Langlands.LocalFactor Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.HeckeEulerProduct

namespace Langlands.TraceFormula.Ordinary.OutsideRatios

/-- List the inverse roots with multiplicity and append zeros to fit a common dimension. -/
theorem eulerPolynomial_factors {U : Type*} [AddCommGroup U] [Module ℂ U]
    [FiniteDimensional ℂ U] (A : Module.End ℂ U) {n : ℕ} (hn : Module.finrank ℂ U ≤ n)
    {B : ℝ} (hb : 0 ≤ B) (he : ∀ z : ℂ, A.HasEigenvalue z → ‖z‖ ≤ B) :
    ∃ a : Fin n → ℂ, (∀ i, ‖a i‖ ≤ B) ∧ eulerPolynomial A = ∏ i, (1 - C (a i) * X) := by
  let m := A.charpoly.roots + Multiset.replicate (n - Module.finrank ℂ U) (0 : ℂ)
  have hcard : Fintype.card m.toEnumFinset = n := by
    unfold m
    rw [Fintype.card_coe, Multiset.card_toEnumFinset, Multiset.card_add,
      Multiset.card_replicate, IsAlgClosed.card_roots_eq_natDegree, LinearMap.charpoly_natDegree,
      Nat.add_sub_of_le hn]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => (e i).val.1, fun i => ?_, ?_⟩
  · have hi := m.mem_of_mem_toEnumFinset (e i).property
    rcases Multiset.mem_add.mp hi with h | h
    · exact he _ ((Module.End.hasEigenvalue_iff_isRoot_charpoly A _).mpr
        ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mp h))
    · change ‖(e i).val.1‖ ≤ B
      rw [(Multiset.mem_replicate.mp h).2, norm_zero]
      exact hb
  · have hm : eulerPolynomial A = eulerFromRoots m := by
      rw [eulerPolynomial, ← eulerFromRoots_eq_reverse A.charpoly_monic, eulerFromRoots_add]
      simp [eulerFromRoots]
    rw [hm, eulerFromRoots, Multiset.prod_map_eq_prod_toEnumFinset, ← Finset.prod_coe_sort]
    exact (e.prod_comp (fun i : m.toEnumFinset => 1 - C i.val.1 * X)).symm

variable {F : Type} [Field F] [NumberField F] {S : Set (FinitePlace F)}
  {D : FinitePlace F → EulerBlock} {n : ℕ} {k : ℝ}

/-- A common bound for the number and size of the inverse Euler roots. -/
def BoundedSpectrum (S : Set (FinitePlace F)) (D : FinitePlace F → EulerBlock)
    (n : ℕ) (k : ℝ) : Prop :=
  ∀ v : S, (D v.val).q = (Ideal.absNorm v.val.asIdeal : ℝ) ∧
    ∃ a : Fin n → ℂ, (∀ i, ‖a i‖ ≤ (D v.val).q ^ k) ∧
      (D v.val).poly = ∏ i, (1 - C (a i) * X)

/-- The product has no prescribed values outside its half-plane of convergence. -/
def eulerProduct (S : Set (FinitePlace F)) (D : FinitePlace F → EulerBlock) (s : ℂ) : ℂ :=
  ∏' v : S, (D v.val).factor s 0

theorem EulerBlock.norm_argument (B : EulerBlock) (s : ℂ) :
    ‖B.argument s 0‖ = B.q ^ (-s.re) := by
  rw [EulerBlock.argument_eq, Complex.norm_exp, Real.rpow_def_of_pos (zero_lt_one.trans B.hq)]
  simp [mul_comm]

private theorem norm_term {B : EulerBlock} {z : ℂ} (hz : ‖z‖ ≤ B.q ^ k) (s : ℂ) :
    ‖z * B.argument s 0‖ ≤ B.q ^ (-(s.re - k)) := by
  rw [norm_mul, EulerBlock.norm_argument]
  refine (mul_le_mul_of_nonneg_right hz (Real.rpow_nonneg (zero_lt_one.trans B.hq).le _)).trans ?_
  rw [← Real.rpow_add (zero_lt_one.trans B.hq), neg_sub, sub_eq_add_neg]

/-- Convergence to a nonzero value by summability of the individual terms. -/
theorem BoundedSpectrum.converges (h : BoundedSpectrum S D n k) (s : ℂ) (hs : 1 + k < s.re) :
    HasProd (fun v : S => (D v.val).factor s 0) (eulerProduct S D s) ∧ eulerProduct S D s ≠ 0 := by
  choose a ha he using fun v : S => (h v).2
  let b (i : Fin n) (v : S) := a v i * (D v.val).argument s 0
  have hσ : 1 < s.re - k := by linarith
  have hc (i : Fin n) : Summable fun v : S => ‖b i v‖ := by
    refine ((summable_absNorm_rpow hσ).subtype S).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro v
    exact (norm_term (ha v i) s).trans_eq (by rw [(h v).1]; rfl)
  have hl (i : Fin n) (v : S) : ‖b i v‖ < 1 :=
    (norm_term (ha v i) s).trans_lt (Real.rpow_lt_one_of_one_lt_of_neg (D v.val).hq (by linarith))
  choose L hn hp using fun i => exists_hasProd_inv_one_sub (b i) (hc i) (hl i)
  have hprod : HasProd (fun v : S => (D v.val).factor s 0) (∏ i, L i) := by
    refine (hasProd_prod (s := Finset.univ) (fun i _ => hp i)).congr_fun ?_
    intro v
    simp only [EulerBlock.factor, EulerBlock.denominator, he, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Finset.prod_inv_distrib, b]
  unfold eulerProduct
  rw [hprod.tprod_eq]
  exact ⟨hprod, Finset.prod_ne_zero_iff.mpr fun i _ => hn i⟩

theorem BoundedSpectrum.hasEulerProduct (h : BoundedSpectrum S D n k) :
    HasEulerProduct S D (eulerProduct S D) := by
  apply (hasEulerProduct_subtype S D _).mp
  refine ⟨1 + k, fun s hs => ?_⟩
  rw [Set.mulIndicator_univ]
  exact h.converges s hs

end Langlands.TraceFormula.Ordinary.OutsideRatios
