import Langlands.Stabilization.StandardModel.SigmaStatement

/-! # Polynomial first derivatives at the identity matrix -/

noncomputable section
namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter MvPolynomial

namespace Tangent

variable {n : ℕ} {ι : Type} {H : Subgroup (ComplexGL n)}

/-- Substitution of a polynomial path, followed by pointwise evaluation. -/
theorem eval_path (f : ι → Polynomial ℂ) (p : MvPolynomial ι ℂ) (t : ℂ) :
    (aeval f p).eval t = eval (fun k => (f k).eval t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp,hq]
  | mul_X p k hp => simp [hp]

/-- Proportional first derivatives of paths through a common point remain
proportional after polynomial substitution. -/
theorem path_coeff (f g : ι → Polynomial ℂ) (c : ℂ)
    (h₀ : ∀ k, (f k).coeff 0 = (g k).coeff 0)
    (h₁ : ∀ k, (f k).coeff 1 = c * (g k).coeff 1) (p : MvPolynomial ι ℂ) :
    (aeval f p).coeff 1 = c * (aeval g p).coeff 1 := by
  have h (q : MvPolynomial ι ℂ) : (aeval f q).coeff 0 = (aeval g q).coeff 0 := by
    simp only [Polynomial.coeff_zero_eq_eval_zero] at h₀ ⊢
    rw [eval_path, eval_path, funext h₀]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
  | mul_X p k hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, Polynomial.mul_coeff_one, Polynomial.mul_coeff_one,
      h p, hp, h₀, h₁]
    ring

/-- Entrywise polynomial path $1+tV$. -/
def line (V : Matrix (Fin n) (Fin n) ℂ) (ij : Fin n × Fin n) : Polynomial ℂ :=
  Polynomial.C ((1 : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2) +
    Polynomial.X * Polynomial.C (V ij.1 ij.2)

/-- Directional derivative at the identity. -/
def slope (V : Matrix (Fin n) (Fin n) ℂ) (p : MvPolynomial (Fin n × Fin n) ℂ) :=
  (aeval (line V) p).coeff 1

variable (V : Matrix (Fin n) (Fin n) ℂ)

theorem line_zero (k : Fin n × Fin n) : (line V k).coeff 0 =
    (1 : Matrix (Fin n) (Fin n) ℂ) k.1 k.2 := by simp [line]

theorem line_one (k : Fin n × Fin n) : (line V k).coeff 1 = V k.1 k.2 := by
  simp [line]

theorem constant (p : MvPolynomial (Fin n × Fin n) ℂ) :
    (aeval (line V) p).coeff 0 = eval (fun ij => (1 : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2) p := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_path]
  simp only [← Polynomial.coeff_zero_eq_eval_zero, line_zero]

theorem slope_X (k : Fin n × Fin n) : slope V (X k) = V k.1 k.2 := by
  rw [slope, aeval_X, line_one]

theorem slope_mul (p q : MvPolynomial (Fin n × Fin n) ℂ) :
    slope V (p * q) = eval (fun ij => (1 : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2) p * slope V q +
      slope V p * eval (fun ij => (1 : Matrix (Fin n) (Fin n) ℂ) ij.1 ij.2) q := by
  unfold slope
  rw [map_mul, Polynomial.mul_coeff_one, constant, constant]

theorem slope_eq (hV : Tangent H V) (p q : MvPolynomial (Fin n × Fin n) ℂ)
    (he : ∀ x ∈ H, eval (fun ij => x.val ij.1 ij.2) p = eval (fun ij => x.val ij.1 ij.2) q) :
    slope V p = slope V q := by
  have h : slope V (p - q) = 0 := hV _ (fun x hx => by rw [map_sub, he x hx, sub_self])
  unfold slope at *
  rwa [map_sub, Polynomial.coeff_sub, sub_eq_zero] at h

theorem slope_zero (f : ι → MvPolynomial (Fin n × Fin n) ℂ) (hf : ∀ k, slope V (f k) = 0)
    (p : MvPolynomial ι ℂ) : slope V (bind₁ f p) = 0 := by
  unfold slope
  rw [aeval_bind₁]
  simpa only [zero_mul] using path_coeff (fun k => aeval (line V) (f k))
    (fun k => aeval (line V) (f k)) 0 (fun _ => rfl)
    (fun k => by rw [zero_mul]; exact hf k) p

theorem slope_C_mul (c : ℂ) (p : MvPolynomial (Fin n × Fin n) ℂ) :
    slope V (C c * p) = c * slope V p := by
  simp [slope, Polynomial.coeff_C_mul]

theorem slope_path (f : Fin n × Fin n → Polynomial ℂ)
    (h₀ : ∀ k, (f k).eval 0 = (1 : Matrix (Fin n) (Fin n) ℂ) k.1 k.2)
    (h₁ : ∀ k, (f k).coeff 1 = V k.1 k.2) (p : MvPolynomial (Fin n × Fin n) ℂ) :
    (aeval f p).coeff 1 = slope V p := by
  simpa only [slope, one_mul] using path_coeff f (line V) 1
    (fun k => by rw [line_zero, Polynomial.coeff_zero_eq_eval_zero, h₀])
    (fun k => by rw [line_one, one_mul, h₁]) p

theorem of_path (f : Fin n × Fin n → Polynomial ℂ)
    (h₀ : ∀ k, (f k).eval 0 = (1 : Matrix (Fin n) (Fin n) ℂ) k.1 k.2)
    (h₁ : ∀ k, (f k).coeff 1 = V k.1 k.2)
    (hm : ∀ t, ∃ x ∈ H, ∀ k, (f k).eval t = x.val k.1 k.2) : Tangent H V := by
  intro p hp
  have h : aeval f p = 0 := by
    apply Polynomial.funext
    intro t
    obtain ⟨x,hx,he⟩ := hm t
    rw [eval_path, funext he, hp x hx, Polynomial.eval_zero]
  change slope V p = 0
  rw [← slope_path V f h₀ h₁, h, Polynomial.coeff_zero]

/-- Coordinate polynomials for conjugation by a fixed matrix. -/
def conjugate (s : ComplexGL n) (ij : Fin n × Fin n) : MvPolynomial (Fin n × Fin n) ℂ :=
  ∑ k, (∑ l, C (s.val ij.1 l) * X (l,k)) * C ((s⁻¹).val k ij.2)

theorem conjugate_eval (s x : ComplexGL n) (ij : Fin n × Fin n) :
    eval (fun k => x.val k.1 k.2) (conjugate s ij) = (s * x * s⁻¹).val ij.1 ij.2 := by
  change _ = (s.val * x.val * (s⁻¹).val) ij.1 ij.2
  simp [conjugate, Matrix.mul_apply]

theorem slope_conjugate (s : ComplexGL n) (c : ℂ) (hc : s.val * V = c • (V * s.val))
    (p : MvPolynomial (Fin n × Fin n) ℂ) : slope V (bind₁ (conjugate s) p) = c * slope V p := by
  unfold slope
  rw [aeval_bind₁]
  apply path_coeff
  · intro k
    rw [constant, line_zero]
    simpa using conjugate_eval s 1 k
  · intro k
    rw [line_one]
    have he : s.val * V * (s⁻¹).val = c • V := by
      rw [hc, Matrix.smul_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    change _ = (c • V) k.1 k.2
    rw [← he]
    simp only [conjugate, map_sum, map_mul, aeval_C, aeval_X, Polynomial.algebraMap_apply,
      Polynomial.finsetSum_coeff, Polynomial.coeff_mul_C, Polynomial.coeff_C_mul, line_one,
      Matrix.mul_apply]
    rfl

end Tangent
end Langlands.Stabilization.StandardModel
