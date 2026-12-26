import Mathlib.GroupTheory.Index
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! # Character indices and component groups in twisted elliptic stabilization -/

namespace Langlands.Stabilization.TwistedElliptic

variable {X Z Y : Type*} [AddCommGroup X] [AddCommGroup Z] [AddCommGroup Y]

/-- Comparison maps for the finite-index calculation in KS (6.4.13)–(6.4.14).
`b` maps invariants to coinvariants and `r` restricts to the centralizer.
`C` is the group of components of the fixed central quotient, mapping to the
ambient component group `T`. Its image pairs with the degree-one cokernel `D`.
`P` is the group of components of the central overlap. Only the underlying
bijections for the two order comparisons are required. -/
structure CoefficientIndices (b : X →+ Z) (r : Z →+ Y)
    (C T : Type*) [AddGroup C] [AddGroup T] (D P : Type*) where
  injective : Function.Injective (r.comp b)
  boundary : (Y ⧸ r.range) →+ C
  boundary_injective : Function.Injective boundary
  projection : C →+ T
  exactness : boundary.range = projection.ker
  degreeOne : projection.range ≃ D
  overlap : r.ker ≃ P

variable {b : X →+ Z} {r : Z →+ Y} {C T : Type*} [AddGroup C] [AddGroup T] {D P : Type*}

/-- Count the factors before introducing the dual component groups. -/
theorem restriction_indices (b : X →+ Z) (r : Z →+ Y) (h : Function.Injective (r.comp b)) :
    b.range.index * r.range.index = (r.comp b).range.index * Nat.card r.ker := by
  have hd : b.range ⊓ r.ker = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨x, rfl⟩, hx⟩
    have hx0 : x = 0 := by
      apply h
      rw [map_zero]
      exact hx
    simp [hx0]
  have hk : b.range.relIndex r.ker = Nat.card r.ker := by
    simpa only [hd, AddSubgroup.card_bot, mul_one] using b.range.relIndex_mul_card r.ker
  have hi := AddSubgroup.relIndex_mul_index (show b.range ≤ b.range ⊔ r.ker from le_sup_left)
  rw [AddSubgroup.relIndex_sup_left, hk] at hi
  rw [← hi, AddMonoidHom.range_comp, AddSubgroup.index_map]
  ring

/-- The dual component count and the cokernel of character restriction. -/
theorem CoefficientIndices.component_count (E : CoefficientIndices b r C T D P) :
    Nat.card C = r.range.index * Nat.card D := by
  have h := AddSubgroup.card_ker_mul_card_range E.projection
  have hc : r.range.index = Nat.card E.boundary.range :=
    Nat.card_congr (Equiv.ofInjective E.boundary E.boundary_injective)
  rw [← E.exactness, Nat.card_congr E.degreeOne, ← hc] at h
  exact h.symm

/-- Combine the two counts. No division or cancellation of a possibly empty
family of elliptic classes is used. -/
theorem CoefficientIndices.order_eq (E : CoefficientIndices b r C T D P) :
    b.range.index * Nat.card C = Nat.card D * (r.comp b).range.index * Nat.card P := by
  rw [E.component_count, ← mul_assoc, restriction_indices b r E.injective, Nat.card_congr E.overlap]
  ring

/-- The real scalar identity after the split determinant, conorm Haar ratio
and degree-one index have been identified with the corresponding orders. -/
theorem coefficient_indices (E : CoefficientIndices b r C T D P) {J c : ℝ} {d : ℕ}
    (hJ : J = (b.range.index : ℝ)) (hc : c = ((r.comp b).range.index : ℝ))
    (hd : d = Nat.card D) : J * Nat.card C = d * c * Nat.card P := by
  rw [hJ, hc, hd]
  exact_mod_cast E.order_eq

end Langlands.Stabilization.TwistedElliptic
