import Langlands.Stabilization.StandardModel.WeylRegrouping

/-! # Counting the Levi orbits and changing the order of summation -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Endoscopy.Parameter

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic FibreComparison WeylRegrouping

universe u v

namespace WeylRegrouping

variable {W M I : Type} [Fintype W] [Fintype M] [Fintype I]
    {n : ℕ} {G : Subgroup (ComplexGL n)} {S : I → Set (ComplexGL n)}
    (D : ∀ x, WeylFibre G (S x)) (N : Diagram D W M)
    (Y : Lifts.{u,v} W) (κ : ℕ) (d : W → ℕ) (r : W → ℂ)
    (ε a : W → M → ℂ) (sign : I → ℂ) (op : ∀ x, (D x).W → ℂ)

private theorem count :
    Fintype.card W * Fintype.card M = Fintype.card I * Fintype.card N.W₀ := by
  let : ∀ x, Fintype (D x).W := fun x => (D x).finite
  rw [← Fintype.card_prod, ← Fintype.card_congr N.horizontal, Fintype.card_sigma]
  simp only [fun x => Fintype.card_congr (N.connected x), Finset.sum_const,
    Finset.card_univ, smul_eq_mul]

private theorem orbit (l : Y.L) (z : ℂ) :
    (Nat.card (Y.Γ l) : ℂ)⁻¹ * (∑ _ : Y.Γ l ⧸ Y.stab l, z) =
    (Fintype.card W : ℂ)⁻¹ * z := by
  have hc := (Y.stab l).index_mul_card
  rw [Subgroup.index_eq_card, Y.order, Nat.card_eq_fintype_card] at hc
  have hn : (Fintype.card (Y.Γ l ⧸ Y.stab l) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [← hc, Nat.cast_mul, mul_inv_rev, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_assoc, inv_mul_cancel_left₀ hn]

private theorem lifts :
    lifted Y d r ε a = (Fintype.card Y.L : ℂ) / Fintype.card W * ∑ w, row d r ε a w := by
  unfold lifted
  simp only [orbit Y]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv,
    mul_assoc]

private def term (p : W × M) : ℂ :=
  (d p.1 : ℂ)⁻¹ * (r p.1 * ε p.1 p.2 * a p.1 p.2)

private theorem horizontalSum :
    ∑ w, row d r ε a w = (Fintype.card M : ℂ)⁻¹ * ∑ p, term d r ε a p := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [row, term, ← Finset.mul_sum]
  ring

omit [Fintype W] [Fintype M] [Fintype I] in
private theorem verticalSum (h : Matches D N κ d r ε a sign op) (x : I) :
    letI := (D x).finite
    (Fintype.card N.W₀ : ℂ)⁻¹ * (∑ j, term d r ε a (N.horizontal ⟨x, j⟩)) =
      (κ : ℂ)⁻¹ * (sign x * spectral (D x) (op x)) := by
  let := (D x).finite
  dsimp only [spectral]
  rw [← Fintype.card_congr (N.connected x), Finset.sum_filter]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold term
  rw [h.det x j]
  by_cases hj : ((D x).action j - 1).det ≠ 0
  · rw [ite_eq_left hj, h.signs x j hj, h.operators x j hj]
    push_cast
    rw [mul_inv_rev]
    ring
  · simp [not_ne_iff.mp hj]

end WeylRegrouping

theorem weylRegrouping : WeylRegroupingStatement.{u,v} := by
  intro W M I _ _ _ _ _ n G S D N Y κ d r ε a sign op h
  have hc := WeylRegrouping.count D N
  have hl := WeylRegrouping.lifts Y d r ε a
  refine ⟨hc, hl, ?_⟩
  let : ∀ x, Fintype (D x).W := fun x => (D x).finite
  have h' : (Fintype.card W : ℂ) * Fintype.card M =
      (Fintype.card I : ℂ) * Fintype.card N.W₀ := by exact_mod_cast hc
  rw [hl, horizontalSum, ← N.horizontal.sum_comp, Fintype.sum_sigma]
  rw [div_eq_mul_inv, mul_assoc, ← mul_assoc (Fintype.card W : ℂ)⁻¹,
    ← mul_inv, h', mul_inv, mul_assoc (Fintype.card I : ℂ)⁻¹, Finset.mul_sum]
  simp_rw [verticalSum D N κ d r ε a sign op h]
  rw [← Finset.mul_sum]
  ring

end Langlands.Stabilization.StandardModel
