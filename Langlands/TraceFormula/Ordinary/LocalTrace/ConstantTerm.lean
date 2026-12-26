import Mathlib.Algebra.Group.AddChar
import Mathlib.Data.Finsupp.Basic
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Analysis.Complex.Basic
import Langlands.Representation.Archimedean.RealCoordinatePolynomials

/-! # Constant terms of exponential polynomials in the truncation parameter

Arthur, *A local trace formula*, Publ. Math. IHÉS 73 (1991), Proposition 4.5 (p. 34), (6.5)
and Proposition 6.1 (p. 46): the truncated kernel `K^T(f)` is asymptotic, as the truncation parameter `T`
tends to infinity in a regular region, to an exponential polynomial `J^T(f)` in `T`, and the
constant term of `J^T(f)` is the preliminary distribution `J̃(f)` of Proposition 6.1. -/

noncomputable section
set_option autoImplicit false

open Filter Topology
open scoped Classical

universe u

namespace Langlands.TraceFormula.Ordinary.LocalTrace

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

/-- An exponential polynomial `T ↦ ∑_ν p_ν(T) e^{ν(T)}` on a subgroup `Λ` of `V`: finitely many
characters `e^ν` of `Λ` of finite order, with polynomial coefficients `p_ν` on `V`. -/
structure ExpPolynomial (Λ : AddSubgroup V) where
  /-- The coefficient `p_ν` of the character `e^ν`, nonzero for finitely many characters. -/
  coeff : AddChar Λ ℂ →₀ (V → ℂ)
  /-- Every character that occurs has finite order. -/
  finiteOrder : ∀ χ ∈ coeff.support, ∃ n : ℕ, 0 < n ∧ ∀ T : Λ, χ (n • T) = 1
  /-- The coefficients are polynomial functions. -/
  polynomial : ∀ χ, coeff χ ∈ Langlands.Archimedean.realCoordinatePolynomials V

namespace ExpPolynomial

variable {Λ : AddSubgroup V}

/-- The value `∑_ν p_ν(T) e^{ν(T)}` at `T ∈ Λ`. -/
def eval (E : ExpPolynomial Λ) (T : Λ) : ℂ :=
  E.coeff.sum fun χ p => p T * χ T

/-- The constant term `p_0(0)`: the value at `0` of the coefficient of the trivial character. -/
def constantTerm (E : ExpPolynomial Λ) : ℂ := E.coeff 1 0

instance : Zero (ExpPolynomial Λ) :=
  ⟨⟨0, by simp, fun _ => by rw [Finsupp.coe_zero, Pi.zero_apply]; exact zero_mem _⟩⟩

instance : Add (ExpPolynomial Λ) :=
  ⟨fun E F => ⟨E.coeff + F.coeff, fun χ hχ => by
      rcases Finset.mem_union.1 (Finsupp.support_add hχ) with h | h
      · exact E.finiteOrder χ h
      · exact F.finiteOrder χ h,
    fun χ => by
      rw [Finsupp.coe_add, Pi.add_apply]
      exact add_mem (E.polynomial χ) (F.polynomial χ)⟩⟩

instance : SMul ℂ (ExpPolynomial Λ) :=
  ⟨fun c E => ⟨c • E.coeff, fun χ hχ => E.finiteOrder χ (Finsupp.support_smul hχ),
    fun χ => by
      rw [Finsupp.coe_smul, Pi.smul_apply]
      exact Subalgebra.smul_mem _ (E.polynomial χ) c⟩⟩

@[simp] theorem coeff_zero : (0 : ExpPolynomial Λ).coeff = 0 := rfl

@[simp] theorem coeff_add (E F : ExpPolynomial Λ) : (E + F).coeff = E.coeff + F.coeff := rfl

@[simp] theorem coeff_smul (c : ℂ) (E : ExpPolynomial Λ) : (c • E).coeff = c • E.coeff := rfl

@[simp] theorem eval_zero (T : Λ) : (0 : ExpPolynomial Λ).eval T = 0 := by
  simp [eval]

theorem eval_add (E F : ExpPolynomial Λ) (T : Λ) : (E + F).eval T = E.eval T + F.eval T := by
  unfold eval
  rw [coeff_add, Finsupp.sum_add_index']
  · intro χ
    simp
  · intro χ p q
    simp [add_mul]

theorem eval_smul (c : ℂ) (E : ExpPolynomial Λ) (T : Λ) : (c • E).eval T = c * E.eval T := by
  unfold eval
  rw [coeff_smul, Finsupp.sum_smul_index' fun χ => by simp, Finsupp.mul_sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

@[simp] theorem constantTerm_zero : (0 : ExpPolynomial Λ).constantTerm = 0 := rfl

theorem constantTerm_add (E F : ExpPolynomial Λ) :
    (E + F).constantTerm = E.constantTerm + F.constantTerm := rfl

theorem constantTerm_smul (c : ℂ) (E : ExpPolynomial Λ) :
    (c • E).constantTerm = c * E.constantTerm := rfl

end ExpPolynomial

/-- `K` is asymptotic along `L` to an exponential polynomial with constant term `c`. -/
def HasConstantTerm (Λ : AddSubgroup V) (L : Filter Λ) (K : Λ → ℂ) (c : ℂ) : Prop :=
  ∃ E : ExpPolynomial Λ, Tendsto (fun T => K T - E.eval T) L (𝓝 0) ∧ E.constantTerm = c

/-- The constant term of an exponential polynomial asymptotic to `K` along `L`, and `0` when
there is none. -/
def constantTerm (Λ : AddSubgroup V) (L : Filter Λ) (K : Λ → ℂ) : ℂ :=
  if h : ∃ c, HasConstantTerm Λ L K c then h.choose else 0

/-- Along `L`, the only exponential polynomials tending to zero have constant term zero. -/
def UniqueConstantTerm (Λ : AddSubgroup V) (L : Filter Λ) : Prop :=
  ∀ E : ExpPolynomial Λ, Tendsto E.eval L (𝓝 0) → E.constantTerm = 0

variable {Λ : AddSubgroup V} {L : Filter Λ}

theorem HasConstantTerm.unique (hU : UniqueConstantTerm Λ L) {K : Λ → ℂ} {c c' : ℂ}
    (h : HasConstantTerm Λ L K c) (h' : HasConstantTerm Λ L K c') : c = c' := by
  obtain ⟨E, hE, rfl⟩ := h
  obtain ⟨E', hE', rfl⟩ := h'
  have hlim : Tendsto (E + (-1 : ℂ) • E').eval L (𝓝 0) := by
    have hsub := hE'.sub hE
    rw [sub_zero] at hsub
    refine hsub.congr fun T => ?_
    rw [ExpPolynomial.eval_add, ExpPolynomial.eval_smul]
    ring
  have h0 := hU _ hlim
  rw [ExpPolynomial.constantTerm_add, ExpPolynomial.constantTerm_smul] at h0
  linear_combination h0

theorem constantTerm_eq (hU : UniqueConstantTerm Λ L) {K : Λ → ℂ} {c : ℂ}
    (h : HasConstantTerm Λ L K c) : constantTerm Λ L K = c := by
  have hex : ∃ c, HasConstantTerm Λ L K c := ⟨c, h⟩
  rw [constantTerm, dite_eq_left hex]
  exact HasConstantTerm.unique hU hex.choose_spec h

theorem HasConstantTerm.add {K K' : Λ → ℂ} {c c' : ℂ} (h : HasConstantTerm Λ L K c)
    (h' : HasConstantTerm Λ L K' c') : HasConstantTerm Λ L (K + K') (c + c') := by
  obtain ⟨E, hE, rfl⟩ := h
  obtain ⟨E', hE', rfl⟩ := h'
  refine ⟨E + E', ?_, ExpPolynomial.constantTerm_add E E'⟩
  have hsum := hE.add hE'
  rw [add_zero] at hsum
  refine hsum.congr fun T => ?_
  rw [Pi.add_apply, ExpPolynomial.eval_add]
  ring

theorem HasConstantTerm.smul (a : ℂ) {K : Λ → ℂ} {c : ℂ} (h : HasConstantTerm Λ L K c) :
    HasConstantTerm Λ L (a • K) (a * c) := by
  obtain ⟨E, hE, rfl⟩ := h
  refine ⟨a • E, ?_, ExpPolynomial.constantTerm_smul a E⟩
  have hmul := hE.const_mul a
  rw [mul_zero] at hmul
  refine hmul.congr fun T => ?_
  rw [Pi.smul_apply, smul_eq_mul, ExpPolynomial.eval_smul]
  ring

theorem constantTerm_add (hU : UniqueConstantTerm Λ L) {K K' : Λ → ℂ}
    (h : ∃ c, HasConstantTerm Λ L K c) (h' : ∃ c, HasConstantTerm Λ L K' c) :
    constantTerm Λ L (K + K') = constantTerm Λ L K + constantTerm Λ L K' := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  rw [constantTerm_eq hU (hc.add hc'), constantTerm_eq hU hc, constantTerm_eq hU hc']

theorem constantTerm_smul (hU : UniqueConstantTerm Λ L) (a : ℂ) {K : Λ → ℂ}
    (h : ∃ c, HasConstantTerm Λ L K c) :
    constantTerm Λ L (a • K) = a * constantTerm Λ L K := by
  obtain ⟨c, hc⟩ := h
  rw [constantTerm_eq hU (hc.smul a), constantTerm_eq hU hc]

section Region

variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Arthur's regular truncation parameters: `T ∈ Λ` with `‖T‖ → ∞` and `δ‖T‖ ≤ α(T)` for each of
the linear forms `α` (the simple roots of a chamber). In the zero space this filter is
bottom. In that case truncation is evaluated directly at zero. -/
def regionFilter (Λ : AddSubgroup W) {ι : Type*} (α : ι → W →ₗ[ℝ] ℝ) (δ : ℝ) : Filter Λ :=
  comap (fun T : Λ => ‖(T : W)‖) atTop ⊓ 𝓟 {T | ∀ i, δ * ‖(T : W)‖ ≤ α i T}

end Region

end Langlands.TraceFormula.Ordinary.LocalTrace
