import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Linear forms from restricted products of local distributions -/

namespace Langlands.Stabilization.StandardModel

universe i g b y

/-- A family of pure functions can be evaluated on every finite window, with
all other coordinates at their defaults. Local linear functionals equal to one
off the declared exceptional sets then give a linear form on the ambient space. -/
def RestrictedProductFormsStatement : Prop :=
  ∀ {I : Type i} {V : I → Type g} [∀ j, Nonempty (V j)]
    {B : Type b} {Y : Type y} (T : Y → Finset I) (f : Y → B → ℂ)
    (g : Y → ∀ j, V j → ℂ)
    (_ : ∀ (t : Finset I) (x : ∀ j, V j), ∃ a, ∀ y, T y ⊆ t →
      f y a = ∏ j ∈ t, g y j (x j))
    (L : ∀ j, (V j → ℂ) →ₗ[ℂ] ℂ)
    (_ : ∀ y j, j ∉ T y → L j (g y j) = 1),
    ∃ R : (B → ℂ) →ₗ[ℂ] ℂ, ∀ y, R (f y) = ∏ j ∈ T y, L j (g y j)

end Langlands.Stabilization.StandardModel
