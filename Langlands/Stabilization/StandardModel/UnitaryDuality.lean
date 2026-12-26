import Langlands.Stabilization.StandardModel.TensorDuality
import Langlands.Stabilization.StandardModel.UnitaryPairs

/-! # Duality for conjugate tensor products -/

noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace Langlands.Stabilization.StandardModel
open Endoscopy.ClassicalReflection TensorDuality UnitaryPairs

universe u

namespace UnitaryDuality

variable {Γ : Type u} [Group Γ] {H : Subgroup Γ} {I J : Type} [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

/-- Conjugate-dual coordinates using the conjugation convention of Mok (2.2.6). -/
def Conjugate (a c : Block H I) (t : Γ) (A : (Sq I)ˣ) : Prop :=
  ∀ h ∈ H, (a.g (t⁻¹*h*t)).valᵀ * A.val * (c.g h).val = A.val

/-- Pairings between opposite coordinates. The two matrices exchange places on the other coset. -/
def Dual (a c : Block H I) (P R : (Sq I)ˣ) : Prop :=
  ∀ x, (a.g x).valᵀ * P.val * (c.u x).val = (if x ∈ H then P.val else R.val) ∧
       (a.u x).valᵀ * R.val * (c.g x).val = (if x ∈ H then R.val else P.val)

/-- Contraction against a matrix in the opposite block. -/
def cross (P : Sq I) (S : Sq J) : Mat I J →ₗ[ℂ] Mat J I →ₗ[ℂ] ℂ where
  toFun X := (pair P S X).comp (Matrix.transposeLinearEquiv J I ℂ ℂ).toLinearMap
  map_add' X Y := by ext; simp
  map_smul' k X := by ext; simp

/-- Pair a block pair with the pair for the two conjugate-dual labels. -/
def twins (P R : (Sq I)ˣ) (Q S : (Sq J)ˣ) : LinearMap.BilinForm ℂ (Pair I J) where
  toFun X :=
    { toFun Y := cross P.val S.val X.1 Y.2 + cross Q.val R.val X.2 Y.1
      map_add' Y Z := by simp [add_add_add_comm]
      map_smul' k Y := by simp [mul_add] }
  map_add' X Y := by apply LinearMap.ext; intro Z; simp [add_add_add_comm]
  map_smul' k X := by apply LinearMap.ext; intro Z; simp [mul_add]

/-- Both signs of tensor induction use the same pairing between square blocks. -/
def square (P R : (Sq I)ˣ) : LinearMap.BilinForm ℂ (Sq I) := cross P.val R.val

end UnitaryDuality

open UnitaryDuality

/-- Realization of conjugate duality, invariant forms on paired and diagonal actions,
and symmetry signs for the self-dual cases. -/
def UnitaryDualityStatement : Prop := ∀ {Γ : Type u} [Group Γ] {H : Subgroup Γ}
    (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (a c : Block H I) (b d : Block H J),
  (∀ (_hi : H.index = 2) (t : Γ), t ∉ H → ∀ (A : (Sq I)ˣ), Conjugate a c t A →
    ∃ P R : (Sq I)ˣ, Dual a c P R ∧ P = A * c.g t ∧
      (a = c → ∀ ε : ℂ, A.valᵀ = ε • (A.val * (a.g (t*t)).val) → R.val = ε • P.valᵀ)) ∧
  ∀ (P R : (Sq I)ˣ) (Q S : (Sq J)ˣ),
    (twins P R Q S).Nondegenerate ∧ (square P R).Nondegenerate ∧
    (Dual a c P R → Dual b d Q S → ∀ δ : ℂ, δ * δ = 1 → ∀ x X Y,
      twins P R Q S (act a b δ x X) (act c d δ x Y) = twins P R Q S X Y) ∧
    (Dual a c P R → ∀ δ : ℂ, δ * δ = 1 → ∀ x X Y,
      square P R (act a a δ x (X,X)).1 (act c c δ x (Y,Y)).1 = square P R X Y) ∧
    (∀ ε ε' : ℂ, ε * ε = 1 → ε' * ε' = 1 → R.val = ε • P.valᵀ → S.val = ε' • Q.valᵀ →
      (∀ X Y, twins P R Q S Y X = (ε * ε') * twins P R Q S X Y) ∧
      (∀ X Y, square P R Y X = square P R X Y)) ∧
    (Dual a c P R → ∀ δ : ℂ, δ * δ = 1 →
      ∃ B : LinearMap.BilinForm ℂ (Pair I I), B.Nondegenerate ∧
        (∀ X Y, B Y X = B X Y) ∧ ∀ x X Y, B (act a c δ x X) (act a c δ x Y) = B X Y)

end Langlands.Stabilization.StandardModel
