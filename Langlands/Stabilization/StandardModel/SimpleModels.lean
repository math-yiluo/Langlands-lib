import Langlands.Stabilization.StandardModel.MultiplicityForms
import Langlands.Stabilization.StandardModel.AdjointSign
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Matrix models of the simple centralizer factors -/

noncomputable section
set_option autoImplicit false
open scoped Matrix TensorProduct
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter MultiplicitySplitting MultiplicityDuality MultiplicityForms
namespace SimpleModels

universe u
variable {G : Type u} [Group G] {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J] (A : Rep G I) (B : Rep G J)

/-- A matrix representation in a basis of a simple multiplicity subspace. -/
structure Model (S : Space I J) where
  l : ℕ+
  rho : G →* ComplexGL l
  e : (Fin l → ℂ) ≃ₗ[ℂ] ↥S
  simple : SimpleFactor rho
  law : ∀ g x, (e ((rho g).val.mulVec x)).val = mat A g * (e x).val * (mat B g)ᵀ
  cont : ∀ [TopologicalSpace G] [IsTopologicalGroup G], Continuous A → Continuous B →
    Continuous rho

variable {A B} {C : Rep G I} {D : Rep G J} {S T : Space I J}

abbrev Vec (a : Model A B S) := Fin a.l → ℂ

def form (b : Form I J) (a : Model A B S) (c : Model C D T) : Vec a →ₗ[ℂ] Vec c →ₗ[ℂ] ℂ :=
  b.compl₁₂ (S.subtype.comp a.e.toLinearMap) (T.subtype.comp c.e.toLinearMap)

def Partners (b : Form I J) (a : Model A B S) (c : Model C D T) : Prop :=
  (form b a c).IsPerfPair ∧ ∀ g x y,
    form b a c ((a.rho g).val.mulVec x) ((c.rho g).val.mulVec y) = form b a c x y

/-- Tensoring a decomposition with an arbitrary coefficient space. -/
def Distributes {K : Type} [DecidableEq K] (S : Space I J) {U : K → Space I J}
    (a : ∀ k, Model A B (U k)) : Prop := ∀ (N : Type) [AddCommGroup N] [Module ℂ N],
    ∃ f : ((k : K) → Vec (a k) ⊗[ℂ] N) ≃ₗ[ℂ] ↥S ⊗[ℂ] N,
      ∀ k x y, ∃ z : S, z.val = ((a k).e x).val ∧ f (Pi.single k (x ⊗ₜ[ℂ] y)) = z ⊗ₜ[ℂ] y

end SimpleModels
open SimpleModels

universe u

def SimpleModelsStatement : Prop := ∀ {G : Type u} [Group G] {I J : Type} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (A : Rep G I) (B : Rep G J) (S : Space I J),
  (Simple (mat A) (mat B) S → Nonempty (Model A B S)) ∧
  (∀ (C : Rep G I) (D : Rep G J) (T : Space I J) (b : Form I J),
    Invariant b A B C D → Perfect b S T → ∀ a : Model A B S, ∀ c : Model C D T, Partners b a c) ∧
  ∀ {K : Type} [Fintype K] [DecidableEq K] (U : K → Space I J),
    DualSplitting.Decomposes (mat A) (mat B) S U →
    ∀ a : ∀ k, Model A B (U k), Distributes S a

end Langlands.Stabilization.StandardModel
