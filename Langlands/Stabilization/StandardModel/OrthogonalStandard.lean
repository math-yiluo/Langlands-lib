import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # The orthogonal factor of a mixed standard tensor -/

noncomputable section
set_option autoImplicit false
open scoped Matrix
namespace Langlands.Stabilization.StandardModel

universe u v

/-- The full special orthogonal action suffices for the vector representation,
provided that in dimension two the image also contains an orientation-reversing
isometry. -/
def OrthogonalStandardStatement : Prop :=
  ∀ {G : Type u} [Group G] {I : Type v} [Fintype I] [DecidableEq I]
    (B : G →* (Matrix I I ℂ)ˣ) (Q : (Matrix I I ℂ)ˣ), Q.valᵀ = Q.val →
    (∀ D : Matrix I I ℂ, Dᵀ * Q.val * D = Q.val → D.det = 1 → ∃ g, (B g).val = D) →
    (Fintype.card I = 2 → ∃ s, (B s).valᵀ * Q.val * (B s).val = Q.val ∧ (B s).val.det = -1) →
    ∀ U : Submodule ℂ (I → ℂ), (∀ g, ∀ y ∈ U, (B g).val *ᵥ y ∈ U) → U = ⊥ ∨ U = ⊤

end Langlands.Stabilization.StandardModel
