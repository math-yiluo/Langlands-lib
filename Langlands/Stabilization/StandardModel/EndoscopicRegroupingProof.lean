import Langlands.Stabilization.StandardModel.EndoscopicRegrouping

/-! # Cancelling the two orbit indices in the endoscopic expansion -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Endoscopy.Parameter

namespace Langlands.Stabilization.StandardModel

open Coefficient FibreComparison EndoscopicRegrouping

universe u v w

namespace EndoscopicRegrouping

variable {I : Type} [Group I] {Y : Type v} {n : ℕ}
    (G : Subgroup (ComplexGL n)) (R : I → Finset (ComplexGL n))
    (B : Y → Orbit.{w} I) (e : Classes R B) (z : ComplexGL n) (m : I)
    (original : ∀ y, I ⧸ (B y).stab → I) (ε a : Y → ℂ) (sign : I → ℂ)
    (b : I → ComplexGL n → ℂ) (σ : Sigma)

private theorem orders (o : Orbit.{w} I) :
    Nat.card o.Out * Nat.card o.Z * componentOrder o.H =
    o.outer.index * Nat.card o.stab * Nat.card o.T * Nat.card o.centre.ker := by
  rw [← o.outer.index_mul_card, o.outer_order, ← Subgroup.card_ker_mul_card_range o.centre,
    o.components, o.stab_order, mul_assoc o.outer.index o.T.index, o.T.index_mul_card,
    ← o.A.index_mul_card, ← o.centre.range.card_mul_index]
  ring

private def reduced (o : Orbit.{w} I) (δ t : ℂ) : ℂ :=
  (Nat.card o.T : ℂ)⁻¹ * ((σ (neutral o.H) : ℂ) * (Nat.card o.centre.ker : ℂ)⁻¹) * δ * t

private theorem split [Fintype I] (o : Orbit.{w} I) (κ : ℕ) (δ t : ℂ) :
    (∑ _ : o.Out ⧸ o.outer,
      (κ : ℂ)⁻¹ * (Nat.card o.Z : ℂ)⁻¹ * (Nat.card o.Out : ℂ)⁻¹ *
        (componentOrder o.H : ℂ)⁻¹ * σ (neutral o.H) * δ * t) =
    (κ : ℂ)⁻¹ * (Fintype.card I : ℂ)⁻¹ * ∑ _ : I ⧸ o.stab, reduced σ o δ t := by
  have hout : (Nat.card o.Out : ℂ) * Nat.card o.Z * componentOrder o.H =
      (o.outer.index : ℂ) * Nat.card o.stab * Nat.card o.T * Nat.card o.centre.ker := by
    exact_mod_cast orders o
  have hi : (Fintype.card I : ℂ) = (o.stab.index : ℂ) * Nat.card o.stab := by
    rw [← Nat.card_eq_fintype_card]
    exact_mod_cast o.stab.index_mul_card.symm
  have hp : (o.outer.index : ℂ) ≠ 0 := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_ne_zero
  have hq : (o.stab.index : ℂ) ≠ 0 := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card (α := o.Out ⧸ o.outer),
    ← Nat.card_eq_fintype_card (α := I ⧸ o.stab), ← Subgroup.index_eq_card]
  calc
    _ = (o.outer.index : ℂ) *
        (((Nat.card o.Out : ℂ) * Nat.card o.Z * componentOrder o.H)⁻¹ *
         ((κ : ℂ)⁻¹ * σ (neutral o.H) * δ * t)) := by simp only [mul_inv]; ring
    _ = _ := by
      rw [hout, hi, reduced]
      simp only [mul_inv]
      field_simp

private theorem translate (hz : ∀ g ∈ neutral G, g * z = z * g) (s : ComplexGL n) :
    cent G (z * s) = cent G s := by
  ext g
  simp only [cent, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff]
  refine and_congr_right fun hg => ?_
  rw [← mul_assoc g, hz g hg, mul_assoc, mul_assoc, mul_left_cancel_iff]

private def term (p : Σ x, ↥(R x)) : ℂ :=
  sign p.1 * ((↑((componentOrder (cent G p.2.val) : ℝ)⁻¹ *
    σ (neutral (cent G p.2.val))) : ℂ) * b (m * p.1) (z * p.2.val))

private theorem atClass (hs : SigmaQuotient σ)
    (h : Matches G R B e z m original ε a sign b) (y : Y) (c : I ⧸ (B y).stab) :
    reduced σ (B y) (ε y) (a y) = term G R z m sign b σ (e ⟨y,c⟩) := by
  have hq := h.quotient y c
  rw [translate G z h.central] at hq
  obtain ⟨ht, h₁, h₂, h₃, h₄, q, hq, hk⟩ := hq
  unfold reduced term
  rw [ht, hs _ _ h₁ h₂ h₃ h₄ q hq, hk, h.signs y c, h.values y c,
      h.component y c, ← mul_assoc m m, h.involution, one_mul]
  push_cast
  ring

private theorem sumClasses [Fintype I] [Fintype Y] (hs : SigmaQuotient σ)
    (h : Matches G R B e z m original ε a sign b) :
    (∑ y, ∑ _ : I ⧸ (B y).stab, reduced σ (B y) (ε y) (a y)) =
      ∑ x, sign x * endoscopic σ G (R x) (fun s => b (m * x) (z * s)) := by
  calc
    _ = ∑ p, term G R z m sign b σ (e p) := by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun c _ =>
        atClass G R B e z m original ε a sign b σ hs h y c
    _ = _ := by
      rw [e.sum_comp, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [endoscopic, ← Finset.sum_coe_sort (R x), Finset.mul_sum]
      rfl

end EndoscopicRegrouping

theorem endoscopicRegrouping : EndoscopicRegroupingStatement.{u,v,w} := by
  intro σ hs I _ _ Y _ n G R B e z m original ε a sign b L _ κ h
  refine ⟨fun y => orders (B y), ?_⟩
  unfold lifted
  simp_rw [EndoscopicRegrouping.split σ]
  rw [← Finset.mul_sum, sumClasses G R B e z m original ε a sign b σ hs h,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end Langlands.Stabilization.StandardModel
