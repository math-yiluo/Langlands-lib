import Langlands.Stabilization.StandardModel.UnitaryPairs
import Langlands.Stabilization.StandardModel.MixedIrreducible
import Mathlib.RepresentationTheory.Irreducible

/-! # Irreducibility of tensor induction for distinct conjugate self-dual blocks -/

noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace Langlands.Stabilization.StandardModel
open Endoscopy.ClassicalReflection UnitaryPairs Representation

universe u

namespace UnitaryIrreducible

variable {Γ : Type u} [Group Γ] {H : Subgroup Γ} {I : Type} [Fintype I] [DecidableEq I]

/-- The two coordinates over the subgroup pair perfectly. -/
def Paired (a : Block H I) : Prop :=
  ∃ P : (Sq I)ˣ, ∀ x ∈ H, (a.g x).valᵀ * P.val * (a.u x).val = P.val

end UnitaryIrreducible

open UnitaryIrreducible

/-- Independent first coordinates give an irreducible representation on the
opposite pair and in the induced model. -/
def UnitaryIrreducibleStatement : Prop :=
  ∀ {Γ : Type u} [Group Γ] {H : Subgroup Γ} (_hi : H.index = 2) (t : Γ), t ∉ H →
  ∀ {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Nonempty I] [Nonempty J]
    (a : Block H I) (b : Block H J), Paired a → Paired b →
    (∀ (D : (Sq I)ˣ) (E : (Sq J)ˣ), ∃ h ∈ H, a.g h = D ∧ b.g h = E) →
    (∀ δ : ℂ, δ * δ = 1 → ∀ U : Submodule ℂ (Pair I J),
      (∀ x, ∀ X ∈ U, act a b δ x X ∈ U) → U = ⊥ ∨ U = ⊤) ∧
    ∀ ρ : Representation ℂ H (Mat I J),
      (∀ (h : H) (X : Mat I J), ρ h X = (a.g h.val).val * X * (b.g (t*h.val*t⁻¹)).valᵀ) →
      (coind H.subtype ρ).IsIrreducible

end Langlands.Stabilization.StandardModel
