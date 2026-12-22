import Langlands.TraceFormula.Ordinary.OutsideCoefficient
import Langlands.LocalFactor.WeilDeligneEulerSum
import Langlands.LocalFactor.Euler.Scaling

/-! # Partial L-functions and normalizing ratios for a whole chamber -/

noncomputable section
set_option autoImplicit false
open Filter Classical Langlands.GMFamily Langlands.LocalFactor
open Langlands.Stabilization.Local.WeightedCharacters
open scoped Topology Polynomial

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open OutsideSplitting OutsideEstimate

namespace Chamber

variable {J I : Type*}

/-- The twisted local Euler polynomial of a collection of weights. -/
def denominator (S : Finset J) (B : J → EulerBlock) (t : J → ℝ) : ℂ[X] :=
  ∏ β ∈ S, (B β).poly.comp (Polynomial.C ((B β).argument 0 (t β)) * Polynomial.X)

/-- Reindex the finite direct sum to compute its Euler polynomial. -/
theorem euler_pi [Fintype J] {U : J → Type*} [∀ j, AddCommGroup (U j)]
    [∀ j, Module ℂ (U j)] [∀ j, FiniteDimensional ℂ (U j)] (A : ∀ j, Module.End ℂ (U j)) :
    eulerPolynomial (LinearMap.pi fun j => A j ∘ₗ LinearMap.proj j) =
      ∏ j, eulerPolynomial (A j) := by
  let e := Fintype.equivFin J
  let d := LinearEquiv.piCongrLeft' ℂ U e
  let T := LinearMap.pi fun j => A j ∘ₗ LinearMap.proj j
  have h : d.conj T = LinearMap.pi fun i => A (e.symm i) ∘ₗ LinearMap.proj i := by
    apply LinearMap.ext
    intro x
    funext i
    have hx := congrFun (d.apply_symm_apply x) i
    exact congrArg (A (e.symm i)) hx
  rw [← eulerPolynomial_conj d T, h, eulerPolynomial_pi]
  exact Equiv.prod_comp e.symm (fun j => eulerPolynomial (A j))

/-- In weight coordinates the denominator is the determinant of the
componentwise twisted operator. -/
theorem denominator_eq_euler (S : Finset J) (B : J → EulerBlock) (t : J → ℝ)
    {U : S → Type*} [∀ j, AddCommGroup (U j)] [∀ j, Module ℂ (U j)]
    [∀ j, FiniteDimensional ℂ (U j)] (A : ∀ j, Module.End ℂ (U j))
    (h : ∀ j : S, (B j.val).poly = eulerPolynomial (A j)) :
    denominator S B t = eulerPolynomial (LinearMap.pi fun j : S =>
      ((B j.val).argument 0 (t j.val) • A j) ∘ₗ LinearMap.proj j) := by
  rw [euler_pi, denominator, ← Finset.prod_coe_sort]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [h j, Langlands.Henniart.Extension.eulerPolynomial_smul]

/-- The meromorphic product of the translated partial functions. -/
def value (S : Finset J) (f : J → PartialL) (t : J → ℝ) (s : ℂ) : ℂ :=
  ∏ β ∈ S, (f β).value ((f β).line s (t β))

theorem meromorphic (S : Finset J) (f : J → PartialL) (t : J → ℝ) :
    Meromorphic (value S f t) := by
  intro z
  refine MeromorphicAt.fun_prod (F := fun β s => (f β).value ((f β).line s (t β)))
    (s := S) (fun β _ => ?_)
  exact meromorphicAt_comp_add_const_iff_meromorphicAt.mpr ((f β).mero _ trivial)

private theorem argument_mul (B : EulerBlock) (s : ℂ) (t : ℝ) :
    B.argument 0 t * (B.q : ℂ) ^ (-s) = B.argument s t := by
  rw [← spectralParameter_eq_cpow B.q (zero_lt_one.trans B.hq)]
  change B.argument 0 t * Complex.exp (-s * (Real.log B.q : ℂ)) = _
  rw [EulerBlock.argument, EulerBlock.argument, ← Complex.exp_add]
  simp [add_comm]

/-- Finite multiplication of the weight products gives a single partial
L-function. The abscissas of convergence need not coincide. -/
theorem hasPartialL {S : Finset J} {N : I → ℕ} {B : I → J → EulerBlock}
    {f : J → PartialL} (hq : ∀ β ∈ S, ∀ v, (B v β).q = N v)
    (hk : ∀ β ∈ S, ∀ v, (B v β).scale = (f β).scale)
    (hf : ∀ β ∈ S, HasEulerProduct Set.univ (fun v => B v β) (f β).value) (t : J → ℝ) :
    HasPartialL N (fun v => denominator S (B v) t) (value S f t) := by
  refine ⟨meromorphic S f t, ?_⟩
  have hh (β : J) (hβ : β ∈ S) :=
    (hasPartialL_iff (B := fun v => B v β) (hq β hβ) (f β).value).mpr
      ⟨(f β).mero, hf β hβ⟩
  filter_upwards [(eventually_all_finset S).mpr (fun β hβ => (hh β hβ).2)] with a ha s hs
  have h (β : J) (hβ : β ∈ S) := ha β hβ ((f β).line s (t β))
    (by simpa [PartialL.line] using hs)
  have he (v : I) : (denominator S (B v) t).eval ((N v : ℂ) ^ (-s)) =
      ∏ β ∈ S, (B v β).poly.eval ((N v : ℂ) ^ (-((f β).line s (t β)))) := by
    rw [denominator, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun β hβ => ?_
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hn : (N v : ℂ) = ((B v β).q : ℂ) := by rw [hq β hβ]; simp
    rw [hn, argument_mul, EulerBlock.argument_eq, hk β hβ, PartialL.line]
    rw [← spectralParameter_eq_cpow (B v β).q (zero_lt_one.trans (B v β).hq)]
    rfl
  refine ⟨fun v => ?_, Finset.prod_ne_zero_iff.mpr fun β hβ => (h β hβ).2.1, ?_⟩
  · rw [he]
    exact Finset.prod_ne_zero_iff.mpr fun β hβ => (h β hβ).1 v
  · refine (hasProd_prod (s := S) (f := fun β v =>
      ((B v β).poly.eval ((N v : ℂ) ^ (-((f β).line s (t β)))))⁻¹)
      (a := fun β => (f β).value ((f β).line s (t β)))
      (fun β hβ => (h β hβ).2.2)).congr_fun fun v => ?_
    rw [he, Finset.prod_inv_distrib]

def ratio (S : Finset J) (f : J → PartialL) (t : J → ℝ) : ℂ :=
  value S f t 0 / value S f t 1

theorem ratio_eq (S : Finset J) (f : J → PartialL) (t : J → ℝ) :
    ratio S f t = ∏ β ∈ S, (f β).ratio (t β) := by
  simp only [ratio, value, PartialL.ratio, Finset.prod_div_distrib]

/-- Choose the weight for each root direction according to the chamber. -/
def select {Y : Type*} (Q : Finset J) (f g : J → Y) (β : J) := if β ∈ Q then f β else g β

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The ratio of two whole-chamber normalizing factors in (3.7). -/
def halfShift (a : Submodule ℝ E) (S : Finset E) (f g : E → PartialL) (x : E) : Family a :=
  fun Q Λ => (ratio S (select Q f g) (coord a x))⁻¹ *
    ratio S (select Q f g) (fun β => coord a x β + Λ (restrictedRoot a β) / 2)

theorem halfShift_eq (a : Submodule ℝ E) (S : Finset E) (f g : E → PartialL) (x : E) :
    halfShift a S f g x = family a S (pairedRatios f g) x := by
  funext Q Λ
  rw [halfShift, ratio_eq, ratio_eq, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun β _ => ?_
  by_cases h : β ∈ Q <;> simp [select, h, pairedRatios, half, shift]

end Chamber
end Langlands.TraceFormula.Ordinary.OutsideRatios
