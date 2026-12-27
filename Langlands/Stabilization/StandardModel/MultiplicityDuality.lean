import Langlands.Stabilization.StandardModel.MultiplicitySplitting
import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal

/-! # Duality of simple factors in the multiplicity matrices -/

noncomputable section
set_option autoImplicit false
open scoped Matrix
namespace Langlands.Stabilization.StandardModel
open MultiplicitySplitting
namespace MultiplicityDuality

universe u
variable {G : Type u} {I J : Type} [Fintype I] [Fintype J]

abbrev Form (I J : Type) := LinearMap.BilinForm ℂ (Matrix I J ℂ)

variable (b : Form I J) (A : G → Matrix I I ℂ) (B : G → Matrix J J ℂ)
    (C : G → Matrix I I ℂ) (D : G → Matrix J J ℂ)

/-- Move the action on the first argument to the second. In an invariant
pairing of group representations one can take `h` to be the inverse of `g`. -/
def Moves : Prop := ∀ g, ∃ h, ∀ X Y, b (A g * X * (B g)ᵀ) Y = b X (C h * Y * (D h)ᵀ)

variable (S T U V : Space I J)

def Separates : Prop := ∀ X ∈ S, (∀ Y ∈ T, b X Y = 0) → X = 0

def Perfect : Prop := Separates b S T ∧ Separates b.flip T S

/-- Left annihilator inside `S`. -/
def perp : Space I J := S ⊓ T.orthogonalBilin b.flip

/-- Split off `U` in `S` by pairing against `V`. -/
def Removes : Prop := Stable A B (perp b S V) ∧ Disjoint U (perp b S V) ∧
  U ⊔ perp b S V = S

end MultiplicityDuality
open MultiplicityDuality

universe u

def MultiplicityDualityStatement : Prop := ∀ {G : Type u} {I J : Type} [Fintype I] [Fintype J]
    (b : Form I J) (A : G → Matrix I I ℂ) (B : G → Matrix J J ℂ)
    (C : G → Matrix I I ℂ) (D : G → Matrix J J ℂ),
  Moves b A B C D → Moves b.flip C D A B →
  (∀ U V, Simple A B U → Simple C D V →
    (∃ X ∈ U, ∃ Y ∈ V, b X Y ≠ 0) → Perfect b U V) ∧
  (∀ S T, Splits A B S → Splits C D T → S ≠ ⊥ → Perfect b S T →
    ∃ U ≤ S, ∃ V ≤ T, Simple A B U ∧ Simple C D V ∧ Perfect b U V) ∧
  (∀ S T U V, Stable A B S → Stable C D T → Stable A B U → Stable C D V →
    U ≤ S → V ≤ T → Perfect b S T → Perfect b U V →
    Removes b A B S U V ∧ Removes b.flip C D T V U ∧
      Perfect b (perp b S V) (perp b.flip T U)) ∧
  ((∀ X Y, b X Y = 0 → b Y X = 0) → ∀ U V, Perfect b U V →
    (∀ X ∈ U, ∀ Y ∈ U, b X Y = 0) →
    Disjoint U V ∧ Perfect b V U ∧ Perfect b (U ⊔ V) (U ⊔ V))

end Langlands.Stabilization.StandardModel
