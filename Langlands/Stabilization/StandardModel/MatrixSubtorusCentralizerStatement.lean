import Langlands.Stabilization.StandardModel.MatrixSchemeStatement

/-! # Centralizers of charted tori -/

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Coefficient

/-- Transport of connectedness and maximal-torus self-centralization to
the full matrix centralizer. -/
def MatrixSubtorusCentralizerStatement : Prop :=
  MatrixSchemeStatement →
  ∀ {n : ℕ} (H T : Subgroup (ComplexGL n)), Reductive H → neutral H = H →
    Nonempty (TorusChart T) → T ≤ H →
    let C := H ⊓ Subgroup.centralizer (T : Set _)
    neutral C = C ∧ ((∀ U, T ≤ U → U ≤ H → Nonempty (TorusChart U) → U = T) → C = T)

end Langlands.Stabilization.StandardModel
