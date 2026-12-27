import Langlands.Stabilization.StandardModel.DualSplitting
import Langlands.Stabilization.StandardModel.UnitaryDuality

/-! # Bilinear forms and duality on the multiplicity tensors -/

noncomputable section
set_option autoImplicit false
open scoped Matrix
namespace Langlands.Stabilization.StandardModel
open MultiplicitySplitting MultiplicityDuality DualSplitting TensorBlocks TensorDuality
namespace MultiplicityForms

universe u

abbrev Rep (G : Type u) [Group G] (I : Type) [Fintype I] [DecidableEq I] :=
  G →* (Matrix I I ℂ)ˣ

variable {G : Type u} [Group G] {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

def mat (A : Rep G I) (g : G) : Matrix I I ℂ := (A g).val

/-- The pairing between the two coordinate representations. -/
def Dual (A C : Rep G I) (P : (Matrix I I ℂ)ˣ) : Prop :=
  ∀ g, (mat A g)ᵀ * P.val * mat C g = P.val

variable (b : Form I J) (A : Rep G I) (B : Rep G J) (C : Rep G I) (D : Rep G J)

def Invariant : Prop := ∀ g X Y,
  b (mat A g * X * (mat B g)ᵀ) (mat C g * Y * (mat D g)ᵀ) = b X Y

def Matched (S : Space I J) : Prop := Invariant b A B C D ∧
  Partners b (mat A) (mat B) (mat C) (mat D) S S

def Internal (S : Space I J) (s : ℂ) : Prop := Invariant b A B A B ∧
  (∀ X Y, b Y X = s * b X Y) ∧ WithInvolution b (mat A) (mat B) S

end MultiplicityForms
open MultiplicityForms

universe u

/-- Rectangles, signed squares, and rectangles fixed by exchange of legs. -/
def MultiplicityFormsStatement : Prop := DualSplittingStatement.{u} →
  MultiplicitySplittingStatement.{u} → MultiplicityDualityStatement.{u} →
  TensorDualityStatement.{0,0} → ∀ {G : Type u} [Group G] {I : Type} [Fintype I] [DecidableEq I]
    (A : Rep G I) (P : (Matrix I I ℂ)ˣ),
    (∀ {J : Type} [Fintype J] [DecidableEq J] (B : Rep G J) (Q : (Matrix J J ℂ)ˣ),
      Closed (mat A) (mat B) →
      (∀ (C : Rep G I) (D : Rep G J), Closed (mat C) (mat D) → Dual A C P → Dual B D Q →
        Matched (pair P.val Q.val) A B C D ⊤) ∧
      (Dual A A P → Dual B B Q → ∀ ε δ : ℂ, P.valᵀ = ε • P.val → Q.valᵀ = δ • Q.val →
        Internal (pair P.val Q.val) A B ⊤ (ε * δ))) ∧
    (Closed (mat A) (mat A) → ∀ η : ℂ, η * η = 1 →
      (∀ C : Rep G I, Closed (mat C) (mat C) → Dual A C P →
        Matched (pair P.val P.val) A A C C (Signed I η)) ∧
      (Dual A A P → ∀ ε : ℂ, ε * ε = 1 → P.valᵀ = ε • P.val →
        Internal (pair P.val P.val) A A (Signed I η) 1)) ∧
    ∀ B : Rep G I, Closed (mat A) (mat B) → Dual A B P →
      Internal (UnitaryDuality.cross P.val P.valᵀ) A B ⊤ 1

end Langlands.Stabilization.StandardModel
