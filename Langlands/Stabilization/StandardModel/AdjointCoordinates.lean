import Langlands.Stabilization.StandardModel.FormAdjoint
import Langlands.Stabilization.StandardModel.UnitaryAdjoint

/-! # Change of basis for the two tensor models of the adjoint action -/

noncomputable section
set_option autoImplicit false
open scoped Matrix
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter Endoscopy.Data.Doubling FormAdjoint
open UnitaryAdjoint (rho tensor sign)
namespace AdjointCoordinates

/-- Columns of an ordered basis with an arbitrary finite index type. -/
structure Frame (n : ℕ) (I : Type) [Fintype I] [DecidableEq I] where
  cols : Matrix (Fin n) I ℂ
  rows : Matrix I (Fin n) ℂ
  left : rows * cols = 1
  right : cols * rows = 1

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]

abbrev Sq (I : Type) := Matrix I I ℂ

/-- Intertwining in arbitrary bases on source and target. -/
def Sends (g : ComplexGL n) (C D : Frame n I) (A : Sq I) : Prop := g.val * C.cols = D.cols * A

/-- For a classical group one frame is used on both legs. -/
def ClassicalModel (C : Frame n I) : Prop :=
  ∀ (G : Subgroup (ComplexGL n)) (J : ComplexGL n) (η : ℂ),
    ClassicalGroup G J → J.valᵀ = (-η) • J.val → η ^ 2 = 1 →
    ∃ e : Sq I ≃ₗ[ℂ] Mat n,
      (∀ X, e X = (C.cols * X * C.colsᵀ) * J.val) ∧
      (∀ X, CurveTangent G (e X) ↔ Xᵀ = η • X) ∧
      ∀ (g : ComplexGL n) (A : Sq I), Preserves J g → Sends g C C A →
        ∀ X, g.val * e X * (g⁻¹).val = e (A * X * Aᵀ)

/-- The graph uses two frames. An element above the other coset switches
which frame is used as source for each coordinate. -/
def UnitaryModel (C D : Frame n I) : Prop :=
  ∃ e : Sq I →ₗ[ℂ] Mat (n+n), Function.Injective e ∧
    (∀ X, e X = tensor (C.cols * X * D.colsᵀ)) ∧
    (∀ Y, CurveTangent (rho n).range Y ↔ ∃ X, e X = Y) ∧
    (∀ (g : ComplexGL n) (A B : Sq I), Sends g C C A → Sends (UnitaryExtension.theta n g) D D B →
      ∀ X, (rho n g).val * e X * ((rho n g)⁻¹).val = e (A * X * Bᵀ)) ∧
    ∀ (g : ComplexGL n) (A B : Sq I), Sends g D C A → Sends (UnitaryExtension.theta n g) C D B →
      ∀ X, (rho n g * swap n).val * e X * ((rho n g * swap n)⁻¹).val =
        e (A * (sign n • Xᵀ) * Bᵀ)

end AdjointCoordinates
open AdjointCoordinates

/-- Transfer the adjoint formulas to the basis of the standard summands. -/
def AdjointCoordinatesStatement : Prop := FormAdjointStatement → UnitaryAdjointStatement →
  ∀ {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] (C : Frame n I),
    ClassicalModel C ∧ ∀ D : Frame n I, UnitaryModel C D

end Langlands.Stabilization.StandardModel
