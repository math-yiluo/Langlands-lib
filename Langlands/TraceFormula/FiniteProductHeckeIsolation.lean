import Langlands.TraceFormula.ProductCharacterIsolation

/-! # Isolation of a constituent with a prescribed family of Hecke characters -/

open Finset

namespace Langlands.TraceFormula

universe u v w a

/-- A trace comparison with fixed coefficients and a variable finite set of
normalized local Hecke tests. -/
def FiniteProductHeckeComparison {I : Type u} {J : Type v} [Fintype I] [Fintype J]
    {P : Type w} {M : P → Type a} [∀ p, MulOneClass (M p)]
    (χ₁ : (p : P) → I → M p →* ℂ) (χ₂ : (p : P) → J → M p →* ℂ)
    (a₁ : I → ℂ) (a₂ : J → ℂ) (c : ℂ) : Prop :=
  ∀ (S : Finset P) (h : (p : P) → M p),
    (∑ i, a₁ i * ∏ p ∈ S, χ₁ p i (h p)) = c * (∑ j, a₂ j * ∏ p ∈ S, χ₂ p j (h p))

/-- If the left constituent is isolated by its full Hecke label and contributes
nonzero weight, one right constituent has that same full label and nonzero weight. -/
theorem exists_matchingProductHeckeCharacter
    {I : Type u} {J : Type v} [Fintype I] [Fintype J]
    {P : Type w} {M : P → Type a} [∀ p, MulOneClass (M p)]
    (χ₁ : (p : P) → I → M p →* ℂ) (χ₂ : (p : P) → J → M p →* ℂ)
    (a₁ : I → ℂ) (a₂ : J → ℂ) (c : ℂ)
    (htrace : FiniteProductHeckeComparison χ₁ χ₂ a₁ a₂ c)
    (i₀ : I) (huniq : ∀ i, (∀ p, χ₁ p i = χ₁ p i₀) → i = i₀) (h₀ : a₁ i₀ ≠ 0) :
    ∃ j, (∀ p, χ₂ p j = χ₁ p i₀) ∧ a₂ j ≠ 0 := by
  classical
  let χ (p : P) := Sum.elim (χ₁ p) (χ₂ p)
  let B := {k : I ⊕ J // ¬ ∀ p : P, χ p k = χ₁ p i₀}
  let bad (k : B) : P := Classical.choose (not_forall.mp k.2)
  let S : Finset P := (univ : Finset B).image bad
  have hlabel (k : I ⊕ J) :
      (∀ p ∈ S, χ p k = χ₁ p i₀) ↔ ∀ p, χ p k = χ₁ p i₀ := by
    refine ⟨?_, fun h p _ => h p⟩
    intro h
    by_contra hn
    let b : B := ⟨k, hn⟩
    exact (Classical.choose_spec (not_forall.mp b.2)) (h (bad b) (mem_image_of_mem bad (mem_univ b)))
  have hlin (p : P) : LinearIndependent ℂ
      (fun z : Set.range (Sum.elim (χ₁ p) (χ₂ p)) => (z.val : M p → ℂ)) :=
    (linearIndependent_monoidHom (M p) ℂ).comp Subtype.val Subtype.val_injective
  have hfibre := sum_twoFamilyLabelFibre_eq (Z := PUnit.{1}) χ₁ χ₂ (fun _ z h => z h) hlin S
    (fun _ => 1) (fun _ => 1) a₁ (fun _ => 1) (fun j => c * a₂ j) (fun _ => 1)
    (fun z h => by
      simpa only [MonoidHom.one_apply, mul_one, one_mul, Finset.mul_sum, mul_assoc]
        using htrace S h) i₀
  simp only [mul_one, eq_self, and_true] at hfibre
  have hleft : ((univ : Finset I).filter fun i => ∀ p ∈ S, χ₁ p i = χ₁ p i₀) = {i₀} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => huniq i ((hlabel (.inl i)).mp h), by rintro rfl; exact fun _ _ => rfl⟩
  rw [hleft, sum_singleton] at hfibre
  by_contra hn
  have hz : (∑ j with ∀ p ∈ S, χ₂ p j = χ₁ p i₀, c * a₂ j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have h := (hlabel (.inr j)).mp (mem_filter.mp hj).2
    have ha : a₂ j = 0 := by
      by_contra hne
      exact hn ⟨j, h, hne⟩
    rw [ha, mul_zero]
  exact h₀ (hfibre.trans hz)

end Langlands.TraceFormula
