import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Basic.Complex.Basic

/-! # Irreducibility of mixed tensor blocks -/

noncomputable section
set_option autoImplicit false
open scoped Matrix
namespace Langlands.Stabilization.StandardModel

universe u v w

namespace MixedIrreducible

variable {G : Type u} {I : Type v} {J : Type w} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]
  (A : G → (Matrix I I ℂ)ˣ) (B : G → (Matrix J J ℂ)ˣ)

/-- The first factor varies independently through GL or the isometries
of an alternating form, with the second factor fixed at one. -/
def Independent : Prop :=
  (∀ D : (Matrix I I ℂ)ˣ, ∃ g, A g = D ∧ B g = 1) ∨
    ∃ P : (Matrix I I ℂ)ˣ, P.valᵀ = -P.val ∧
      ∀ D : Matrix I I ℂ, Dᵀ * P.val * D = P.val → ∃ g, (A g).val = D ∧ B g = 1

/-- Stability under the second coordinate alone. -/
def Stable (W : Submodule ℂ (J → ℂ)) : Prop :=
  ∀ g, ∀ y ∈ W, (B g).val *ᵥ y ∈ W

/-- The standard action on a rectangular tensor block. -/
def Preserved (U : Submodule ℂ (Matrix I J ℂ)) : Prop :=
  ∀ g, ∀ X ∈ U, (A g).val * X * (B g).valᵀ ∈ U

end MixedIrreducible

open MixedIrreducible

/-- A subspace invariant under an independent left factor and the joint action
is determined by a single invariant subspace of the second coordinate. -/
def MixedIrreducibleStatement : Prop :=
  ∀ {G : Type u} {I : Type v} {J : Type w} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : G → (Matrix I I ℂ)ˣ) (B : G → (Matrix J J ℂ)ˣ),
    Independent A B → ∀ U, Preserved A B U →
      (∃ W, Stable B W ∧ ∀ X, X ∈ U ↔ ∀ i, X.row i ∈ W) ∧
      ((∀ W, Stable B W → W = ⊥ ∨ W = ⊤) → U = ⊥ ∨ U = ⊤)

end Langlands.Stabilization.StandardModel
