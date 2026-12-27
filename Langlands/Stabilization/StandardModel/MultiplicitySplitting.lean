import Langlands.Stabilization.StandardModel.TensorBlocks
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Simple factors in the multiplicity matrices -/

noncomputable section
set_option autoImplicit false
open scoped Matrix
namespace Langlands.Stabilization.StandardModel
namespace MultiplicitySplitting

universe u

variable {G : Type u} {I J : Type} [Fintype I] [Fintype J]
  (A : G → Matrix I I ℂ) (B : G → Matrix J J ℂ)

abbrev Space (I J : Type) := Submodule ℂ (Matrix I J ℂ)

/-- The two matrices of adjoints must occur for the same group element. -/
def Closed : Prop := ∀ g, ∃ h, A h = (A g)ᴴ ∧ B h = (B g)ᴴ

def Stable (S : Space I J) : Prop :=
  ∀ g, ∀ X ∈ S, A g * X * (B g)ᵀ ∈ S

/-- A nonzero invariant subspace with no proper nonzero invariant subspace. -/
def Simple (S : Space I J) : Prop :=
  S ≠ ⊥ ∧ Stable A B S ∧ ∀ T ≤ S, Stable A B T → T = ⊥ ∨ T = S

/-- Addition of the embedded components. -/
def total {K : Type} [Fintype K] (T : K → Space I J) :
    ((k : K) → ↥(T k)) →ₗ[ℂ] Matrix I J ℂ where
  toFun x := ∑ k, (x k).val
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]

/-- An internal finite direct sum. Empty families are allowed for zero spaces. -/
def Splits (S : Space I J) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (T : K → Space I J),
    (∀ k, Simple A B (T k)) ∧ Function.Injective (total T) ∧ LinearMap.range (total T) = S

end MultiplicitySplitting
open MultiplicitySplitting TensorBlocks

universe u

/-- Complete reducibility for simultaneous two-sided actions closed under
adjoints, including the signed square multiplicities. -/
def MultiplicitySplittingStatement : Prop := ∀ {G : Type u} {I : Type} [Fintype I]
    (A : G → Matrix I I ℂ),
  (∀ {J : Type} [Fintype J] (B : G → Matrix J J ℂ), Closed A B →
    ∀ S, Stable A B S →
      (∃ T, Stable A B T ∧ IsCompl S T ∧
        ∀ X, X ∈ T ↔ ∀ Y ∈ S, (Yᴴ * X).trace = 0) ∧ Splits A B S) ∧
  ((∀ g, ∃ h, A h = (A g)ᴴ) → ∀ η : ℂ, Splits A A (Signed I η))

end Langlands.Stabilization.StandardModel
