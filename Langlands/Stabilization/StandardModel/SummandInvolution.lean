import Mathlib.Data.Sigma.Basic
import Mathlib.Logic.Equiv.Defs

/-! # Lifting duality from blocks to their constituent indices -/

set_option autoImplicit false
namespace Langlands.Stabilization.StandardModel
namespace SummandInvolution

universe u v w
variable {I : Type u} {F : I → Type v} (K : ∀ i, F i → Type w)
  (R : ∀ i j (a : F i) (b : F j), K i a → K j b → Prop)
  (T : ∀ i (a : F i), K i a → Prop)

/-- A choice of splitting at a fixed block, with its internal involution. -/
def Within (i : I) (a : F i) : Prop :=
  ∃ r : K i a → K i a, Function.Involutive r ∧
    ∀ k, R i i a a k (r k) ∧ (r k = k → T i a k)

/-- Two splittings with a matching of their indices in both directions. -/
def Across (i j : I) (a : F i) (b : F j) : Prop :=
  ∃ e : K i a ≃ K j b, ∀ k, R i j a b k (e k) ∧ R j i b a (e k) k

abbrev Total (f : ∀ i, F i) := Σ i, K i (f i)

/-- A single involution on all indices over the chosen splittings. -/
def Lifts (d : I → I) (f : ∀ i, F i) (D : Total K f → Total K f) : Prop :=
  Function.Involutive D ∧ ∀ i k, ∃ l,
    D ⟨i,k⟩ = ⟨d i,l⟩ ∧ R i (d i) (f i) (f (d i)) k l ∧ (D ⟨i,k⟩ = ⟨i,k⟩ → T i (f i) k)

end SummandInvolution
open SummandInvolution

universe u v w

def SummandInvolutionStatement : Prop := ∀ {I : Type u} (d : I → I), Function.Involutive d →
  ∀ (F : I → Type v) (K : ∀ i, F i → Type w)
    (R : ∀ i j (a : F i) (b : F j), K i a → K j b → Prop) (T : ∀ i (a : F i), K i a → Prop),
    (∀ i, d i = i → ∃ a, Within K R T i a) →
    (∀ i j, d i = j → i ≠ j → ∃ a b, Across K R i j a b) →
    ∃ (f : ∀ i, F i) (D : Total K f → Total K f), Lifts K R T d f D

end Langlands.Stabilization.StandardModel
