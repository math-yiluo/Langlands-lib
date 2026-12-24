import Langlands.Stabilization.StandardModel.AdjointSign
import Langlands.Endoscopy.Data.Doubling
import Langlands.Endoscopy.Parameter.UnitaryExtension
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # The unitary dual Lie algebra in tensor coordinates -/

noncomputable section
set_option autoImplicit false
open scoped Classical Matrix

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Endoscopy.Data.Doubling Shimura.KottwitzDual

namespace UnitaryAdjoint

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

abbrev rho (n : ℕ) := graph (UnitaryExtension.theta n)

def sign (n : ℕ) : ℂ := -((-1 : ℂ) ^ (n-1))

/-- Inverse of the signed antidiagonal in the pinned action. -/
abbrev form (n : ℕ) : ComplexGL n := (signedAntidiagonalUnit n ℂ)⁻¹

/-- The two diagonal blocks are related by the differential of the pinned involution. -/
def tensor {n : ℕ} (Z : Mat n) : Mat (n+n) :=
  blocks (Z * (form n).val) 0 0 ((sign n • Zᵀ) * (form n).val)

end UnitaryAdjoint

open UnitaryAdjoint

/-- The doubled Lie algebra, the action of the complex dual group and the action
of the nontrivial Galois element on its tensor coordinates. -/
def UnitaryAdjointStatement : Prop := ∀ n : ℕ,
  (∀ X : Mat (n+n), CurveTangent (rho n).range X ↔ ∃! Z : Mat n, tensor Z = X) ∧
  (∀ (g : ComplexGL n) (Z : Mat n),
    (rho n g).val * tensor Z * ((rho n g)⁻¹).val =
      tensor (g.val * Z * (UnitaryExtension.theta n g).valᵀ)) ∧
  ∀ Z : Mat n, (swap n).val * tensor Z * ((swap n)⁻¹).val = tensor (sign n • Zᵀ)

end Langlands.Stabilization.StandardModel
