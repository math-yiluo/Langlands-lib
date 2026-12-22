import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Finite.Prod

/-! # Finite simultaneous enlargement for the endoscopic splitting formula -/

namespace Langlands.Stabilization.Vanishing

/-- Enlarge the support of a weighted sum to allow all the translations in the
split terms. Only the *total* function has to vanish off the original support. -/
def OrbitClosureStatement {Λ T I : Type*} [CommGroup T] [Fintype I]
    (pos : Λ → T) (_hinj : Function.Injective pos)
    (Q : I → Type*) [∀ i, Group (Q i)] [∀ i, Finite (Q i)]
    (shift : ∀ i, Q i →* T) (S : Finset Λ) : Prop :=
  ∃ U : Finset Λ, S ⊆ U ∧
    (∀ i x, x ∈ U → ∀ a : Q i, ∀ y, pos y = pos x * shift i a → y ∈ U) ∧
    ∀ (f : Λ → ℂ) (e : I → ℂ) (X : I → Λ → ℂ),
      (∀ x, x ∉ S → f x = 0) → (∀ x, f x = ∑ i, e i * X i x) →
        ∑ x ∈ S, f x = ∑ i, e i * ∑ x ∈ U, X i x

end Langlands.Stabilization.Vanishing
