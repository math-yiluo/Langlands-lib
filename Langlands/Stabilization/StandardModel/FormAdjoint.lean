import Langlands.Stabilization.StandardModel.AdjointSign
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Classical adjoint action in tensor coordinates -/

noncomputable section
set_option autoImplicit false
open scoped Classical Matrix

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter

namespace FormAdjoint

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

/-- The isometries of a nondegenerate bilinear form. -/
def Preserves (J : ComplexGL n) (g : ComplexGL n) : Prop := g.valᵀ * J.val * g.val = J.val

/-- The special isometries are contained in the dual group and the dual group
preserves the form. -/
def ClassicalGroup (G : Subgroup (ComplexGL n)) (J : ComplexGL n) : Prop :=
  (∀ g ∈ G, Preserves J g) ∧ (∀ g, Preserves J g → g.val.det = 1 → g ∈ G)

end FormAdjoint

open FormAdjoint

/-- The tensor `Z` corresponds to `Z * J` in the Lie algebra, with opposite
transpose parity to the defining form. The correspondence respects every
isometry, including those outside the special isometry group. -/
def FormAdjointStatement : Prop :=
  ∀ {n : ℕ} (G : Subgroup (ComplexGL n)) (J : ComplexGL n) (η : ℂ),
    ClassicalGroup G J → J.valᵀ = (-η) • J.val → η ^ 2 = 1 →
    (∀ Z : Mat n, CurveTangent G (Z * J.val) ↔ Zᵀ = η • Z) ∧
    (∀ X : Mat n, CurveTangent G X → ∃! Z : Mat n, Zᵀ = η • Z ∧ Z * J.val = X) ∧
    ∀ g : ComplexGL n, Preserves J g → ∀ Z : Mat n,
      g.val * (Z * J.val) * (g⁻¹).val = (g.val * Z * g.valᵀ) * J.val

end Langlands.Stabilization.StandardModel
