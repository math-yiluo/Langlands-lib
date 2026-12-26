import Langlands.Endoscopy.Classical.ReflectionInduction

/-! # Ordered tensor blocks and induction for the unitary series -/

noncomputable section
set_option autoImplicit false
open scoped Classical Matrix

namespace Langlands.Stabilization.StandardModel
open Endoscopy.ClassicalReflection Representation

universe u

namespace UnitaryPairs

variable {Γ : Type u} [Group Γ] {H : Subgroup Γ} {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

/-- Two coordinates of a homomorphism into the group with the two GL factors
exchanged outside `H`. -/
structure Block (H : Subgroup Γ) (I : Type) [Fintype I] [DecidableEq I] where
  g : Γ → (Sq I)ˣ
  u : Γ → (Sq I)ˣ
  one : g 1 = 1 ∧ u 1 = 1
  inside : ∀ x ∈ H, ∀ y, g (x*y) = g x * g y ∧ u (x*y) = u x * u y
  outside : ∀ x ∉ H, ∀ y, g (x*y) = g x * u y ∧ u (x*y) = u x * g y

variable (a : Block H I) (b : Block H J)

def first : H →* (Sq I)ˣ where
  toFun x := a.g x.val
  map_one' := a.one.1
  map_mul' x y := (a.inside _ x.property y.val).1

abbrev Pair (I J : Type) := Mat I J × Mat J I

/-- The action on a pair of opposite blocks. -/
def act (δ : ℂ) (x : Γ) (p : Pair I J) : Pair I J :=
  ((a.g x).val * (if x ∈ H then p.1 else δ • p.2ᵀ) * (b.u x).valᵀ,
    (b.g x).val * (if x ∈ H then p.2 else δ • p.1ᵀ) * (a.u x).valᵀ)

/-- Ordinary induction in the function model with right translation. -/
def Induces (t : Γ) (δ : ℂ) : Prop :=
  ∃ ρ : Representation ℂ H (Mat I J),
    (∀ (h : H) (X : Mat I J), ρ h X = (a.g h.val).val * X * (b.g (t*h.val*t⁻¹)).valᵀ) ∧
    ∃ e : Pair I J ≃ₗ[ℂ] ↥(coindV H.subtype ρ),
      (∀ p x, (e p).val x = (act a b δ x p).1 * (b.g t).valᵀ) ∧
      ∀ x p, e (act a b δ x p) = coind H.subtype ρ x (e p)

/-- Individual signed interchange and the splitting for a repeated block. -/
def Diagonal (hi : H.index = 2) (t : Γ) (ht : t ∉ H) : Prop :=
  (∀ (δ : ℂ) (x : Γ) (X : Sq I),
    (act a a δ x (X,X)).1 * (a.g t).valᵀ =
      Endoscopy.ClassicalReflection.Unitary.asai hi t ht δ (first a) x (X * (a.g t).valᵀ)) ∧
  ∃ e : Pair I I ≃ₗ[ℂ] Pair I I,
    (∀ p, e p = ((p.1 + p.2) * (a.g t).valᵀ, (p.1 - p.2) * (a.g t).valᵀ)) ∧
    ∀ x p, e (act a a 1 x p) =
      (Endoscopy.ClassicalReflection.Unitary.asai hi t ht 1 (first a) x (e p).1,
       Endoscopy.ClassicalReflection.Unitary.asai hi t ht (-1) (first a) x (e p).2)

end UnitaryPairs

open UnitaryPairs

/-- The two off-diagonal blocks realize induction. For a repeated block this
splits into the two Asai actions. -/
def UnitaryPairsStatement : Prop := ∀ {Γ : Type u} [Group Γ] {H : Subgroup Γ}
    (hi : H.index = 2) (t : Γ) (ht : t ∉ H)
    (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (a : Block H I) (b : Block H J),
  (∀ δ : ℂ, δ * δ = 1 → Induces a b t δ) ∧ Diagonal a hi t ht

end Langlands.Stabilization.StandardModel
