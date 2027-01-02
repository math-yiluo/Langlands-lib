import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Data.List.OfFn

/-! # Operators between consecutive derivatives in the spectral expansion -/

noncomputable section
set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete

namespace OrderedIntertwiners

variable {Par : Type*} {E : Par → Type*} [∀ P, NormedAddCommGroup (E P)]
    [∀ P, NormedSpace ℂ (E P)] {m : ℕ}
    (M : ∀ Q P, E P →L[ℂ] E Q) (P : Par) (X : Fin m → Par × Par)
    (D : ∀ i, E (X i).2 →L[ℂ] E (X i).1)

/-- A differentiated adjacent operator, transported to the base block on both sides. -/
def slot (i : Fin m) : E P →L[ℂ] E P :=
  (M P (X i).1).comp ((D i).comp (M (X i).2 P))

/-- Noncommutative product in increasing slot order, with the identity for the empty word. -/
def word : E P →L[ℂ] E P := (List.ofFn (slot M P X D)).prod

/-- A chain of derivatives with one undifferentiated link between consecutive slots.
`Q` is the target block for the entire chain. -/
def linked (Q : Par) : List (Fin m) → (E P →L[ℂ] E Q)
  | [] => M Q P
  | i :: l => (M Q (X i).1).comp ((D i).comp (linked (X i).2 l))

/-- Unweighted word for the imaginary parameter with projected coordinates `s`.
The derivative is in the complex argument of the rank-one operator. -/
def axisWord (Φ : ∀ i, ℂ → E (X i).2 →L[ℂ] E (X i).1) (s : Fin m → ℝ) :
    E P →L[ℂ] E P :=
  word M P X (fun i => deriv (Φ i) ((s i : ℂ) * Complex.I))

end OrderedIntertwiners

open OrderedIntertwiners

/-- The two presentations agree under the change of parabolic and diagonal laws. -/
def OrderedLinksStatement : Prop :=
  ∀ {Par : Type*} {E : Par → Type*} [∀ P, NormedAddCommGroup (E P)]
    [∀ P, NormedSpace ℂ (E P)] (M : ∀ Q P, E P →L[ℂ] E Q),
    (∀ Q, M Q Q = 1) → (∀ Q R T, (M Q R).comp (M R T) = M Q T) →
    ∀ (P : Par) {m : ℕ} (X : Fin m → Par × Par)
      (D : ∀ i, E (X i).2 →L[ℂ] E (X i).1),
      word M P X D = linked M P X D P (List.ofFn id) ∧
      (m = 0 → word M P X D = 1) ∧
      ∀ Q l, linked M P X D Q l = (M Q P).comp ((l.map (slot M P X D)).prod)

end Langlands.TraceFormula.TwistedDiscrete
