import Langlands.Stabilization.StandardModel.SigmaStatement

/-! # Single-component comparison for a toral identity component -/

open scoped Classical
namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Coefficient

/-- The torus case of Arthur's Theorem 8.1. The action on the character
lattice can be any action induced by the component. -/
def TorusComparisonStatement : Prop :=
  ∀ {n : ℕ} (G : Subgroup (ComplexGL n)), Nonempty (TorusChart (neutral G)) →
    ∀ g ∈ G, (∃ k : ℕ, 0 < k ∧ g ^ k ∈ neutral G) →
    ∀ D : WeylFibre G (Component G g),
      weylSize D = 1 ∧
      (∃ R, EllReps G (Component G g) R) ∧
      (∀ w : D.W, let d := (D.action w - 1).det
        iWeight D = (d.natAbs : ℝ)⁻¹ ∧
        ∀ s ∈ Component G g, (Elliptic G s ↔ d ≠ 0) ∧
          (d ≠ 0 → componentOrder (cent G s) = d.natAbs ∧ neutral (cent G s) = ⊥ ∧
            ∃ t ∈ neutral G, t * g * t⁻¹ = s)) ∧
      ∀ R, EllReps G (Component G g) R → ∀ σ : Sigma,
        eWeight σ G R = iWeight D * σ (n := n) ⊥

end Langlands.Stabilization.StandardModel
