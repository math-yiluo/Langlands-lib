import Langlands.Stabilization.StandardModel.MatrixTorusConjugacy

/-! # Semisimple elements of connected matrix groups lie in maximal tori -/

noncomputable section

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter

set_option autoImplicit false

/-- Every semisimple element of a Zariski-closed subgroup of `GL_n(ℂ)` that is connected in the
classical topology lies in a maximal torus of the subgroup (Borel, *Linear Algebraic Groups*,
Theorem 11.10). -/
def MatrixSemisimpleMaximalTorusStatement : Prop :=
  ∀ {n : ℕ} (G : Subgroup (ComplexGL n)), Algebraic G → IsConnected (G : Set (ComplexGL n)) →
    ∀ g ∈ G, Module.End.IsSemisimple (Matrix.toLin' g.val) →
      ∃ S : Subgroup (ComplexGL n), IsMaximalMatrixTorus G S ∧ g ∈ S

end Langlands.Stabilization.StandardModel
