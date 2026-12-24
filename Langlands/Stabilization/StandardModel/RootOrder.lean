import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Algebra.Ring.Int.Parity

/-! # Leading terms of the shifted global factors -/

noncomputable section
set_option autoImplicit false
open scoped Classical Topology
open Filter

namespace Langlands.Stabilization.StandardModel

namespace RootOrder

/-- Half-integer germs of one standard factor. A pole has negative order. -/
structure Factor where
  L : ℂ → ℂ
  order : ℤ → ℤ
  c : ℤ → ℂ
  nonzero : ∀ k, c k ≠ 0
  leading : ∀ k : ℤ, Tendsto (fun z : ℂ => L (k / 2 + z) / z ^ order k)
    (𝓝[≠] 0) (𝓝 (c k))
  outside : ∀ k, k < 0 ∨ 2 < k → order k = 0

/-- Twice the argument in the SL₂ product at one, numbered from zero. -/
def shift (n j : ℕ) : ℤ := (n : ℤ) + 1 - 2 * j

def shifted (A : Factor) (n : ℕ) (z : ℂ) : ℂ :=
  ∏ j ∈ Finset.range n, A.L ((shift n j : ℂ) / 2 + z)

def total (A : Factor) (n : ℕ) : ℤ := ∑ j ∈ Finset.range n, A.order (shift n j)

def coefficient (A : Factor) (n : ℕ) : ℂ := ∏ j ∈ Finset.range n, A.c (shift n j)

def ratio (A B : Factor) (n : ℕ) (z : ℂ) : ℂ := shifted B n (-z) / shifted A n z

/-- Comparison to a contragredient, with the equality of orders from the
adjoint relation. The leading coefficients may differ. -/
def Quotient : Prop := ∀ (A B : Factor) (n : ℕ), A.order = B.order →
  Tendsto (ratio A B n) (𝓝[≠] 0)
    (𝓝 ((-1 : ℂ) ^ total A n * (coefficient B n / coefficient A n)))

/-- The self-dual functional equation at the centre and the equality of
orders at the two ends of the critical strip. -/
structure Equation (A : Factor) (ε : ℂ → ℂ) : Prop where
  continuous : ContinuousAt ε (1 / 2)
  reflected : ∀ᶠ z : ℂ in 𝓝[≠] 0, A.L (1 / 2 + z) = ε (1 / 2 + z) * A.L (1 / 2 + -z)
  ends : A.order 0 = A.order 2

def SelfDual : Prop := ∀ (A : Factor) (ε : ℂ → ℂ), Equation A ε →
  ∀ n : ℕ, 0 < n → Tendsto (ratio A A n) (𝓝[≠] 0)
    (𝓝 (if Even n then ε (1 / 2) else if n = 1 then (-1 : ℂ) ^ A.order 2 else 1))

end RootOrder

/-- The contribution of a shifted standard factor to the normalizing factor. -/
def RootOrderStatement : Prop := RootOrder.Quotient ∧ RootOrder.SelfDual

end Langlands.Stabilization.StandardModel
