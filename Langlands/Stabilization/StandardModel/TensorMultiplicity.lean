import Langlands.Stabilization.StandardModel.TensorTypes
import Mathlib.LinearAlgebra.Matrix.Basis

/-! # Counting selected copies in different simple tensor bases -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter TensorTypes
universe v
namespace TensorMultiplicity

variable {P : Type v} [Group P] {I : Type} (A : I → Label P)

abbrev Coords := Σ i, (A i).Idx

/-- Each summand is a single copy, with action given on the corresponding
basis vectors by its two simple factors. -/
def Acts {V : Type} [AddCommGroup V] [Module ℂ V] (a : Module.Basis (Coords A) ℂ V)
    (T : P → SL₂ → Module.End ℂ V) : Prop :=
  ∀ p h i j, T p h (a ⟨i,j⟩) = ∑ k, (A i).action p h k j • a ⟨i,k⟩

end TensorMultiplicity
open TensorMultiplicity

/-- The number of selected copies is independent of a simple tensor
presentation when the scalar attached to a parameter type is consistent. -/
def TensorMultiplicityStatement : Prop := TensorTypesStatement.{v} →
  ∀ {P : Type v} [Group P] {V : Type} [AddCommGroup V] [Module ℂ V]
    {I J : Type} [Fintype I] [Fintype J] (A : I → Label P) (B : J → Label P)
    (a : Module.Basis (Coords A) ℂ V) (b : Module.Basis (Coords B) ℂ V)
    (T : P → SL₂ → Module.End ℂ V), Acts A a T → Acts B b T →
    (∃ e : Coords A ≃ Coords B, ∀ x, b.repr (a x) (e x) ≠ 0 ∧ (A x.1).Same (B (e x).1)) ∧
    ∀ (z : I → ℂ) (w : J → ℂ), (∀ i j, Equivalent (A i).mu (B j).mu → z i = w j) →
      Nonempty ({i // (A i).Selected (z i)} ≃ {j // (B j).Selected (w j)})

end Langlands.Stabilization.StandardModel
