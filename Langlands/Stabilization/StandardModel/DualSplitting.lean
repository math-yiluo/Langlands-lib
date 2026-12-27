import Langlands.Stabilization.StandardModel.MultiplicityDuality

/-! # Dual indices for irreducible multiplicity factors -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.StandardModel
open MultiplicitySplitting MultiplicityDuality
namespace DualSplitting

universe u
variable {G : Type u} {I J : Type} [Fintype I] [Fintype J]
    (b : Form I J) (A : G → Matrix I I ℂ) (B : G → Matrix J J ℂ)
    (C : G → Matrix I I ℂ) (D : G → Matrix J J ℂ) (S T : Space I J)

/-- A specified family giving the internal direct sum. -/
def Decomposes {K : Type} [Fintype K] (U : K → Space I J) : Prop :=
  (∀ k, Simple A B (U k)) ∧ Function.Injective (total U) ∧ LinearMap.range (total U) = S

/-- The two decompositions use a common finite index set. -/
def Partners : Prop := ∃ (K : Type) (_ : Fintype K) (U V : K → Space I J),
  Decomposes A B S U ∧ Decomposes C D T V ∧ ∀ k, Perfect b (U k) (V k)

/-- A single internal sum with a duality involution. -/
def WithInvolution : Prop := ∃ (K : Type) (_ : Fintype K) (U : K → Space I J) (d : K → K),
  Decomposes A B S U ∧ Function.Involutive d ∧ ∀ k, Perfect b (U k) (U (d k))

end DualSplitting
open DualSplitting

universe u

def DualSplittingStatement : Prop := MultiplicitySplittingStatement.{u} →
  MultiplicityDualityStatement.{u} → ∀ {G : Type u} {I J : Type} [Fintype I] [Fintype J]
    (b : Form I J) (A : G → Matrix I I ℂ) (B : G → Matrix J J ℂ), Closed A B →
    (∀ (C : G → Matrix I I ℂ) (D : G → Matrix J J ℂ), Closed C D →
      Moves b A B C D → Moves b.flip C D A B →
      ∀ S T, Stable A B S → Stable C D T → Perfect b S T → Partners b A B C D S T) ∧
    (Moves b A B A B → Moves b.flip A B A B → (∀ X Y, b X Y = 0 → b Y X = 0) →
      ∀ S, Stable A B S → Perfect b S S → WithInvolution b A B S)

end Langlands.Stabilization.StandardModel
