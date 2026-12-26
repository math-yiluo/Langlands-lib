import Langlands.Stabilization.StandardModel.MatrixTorusConjugacy

/-! # Statement: self-centralizing tori of the centralizer of a semisimple element -/

noncomputable section

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter

set_option autoImplicit false

/-- Let `G ⊆ GL_n(ℂ)` be a Zariski-closed subgroup that is connected in the classical topology,
let `s ∈ G` be semisimple and let `H` be the identity component of the centralizer of `s` in
`G`. A matrix torus `T ⊆ H` that is its own centralizer in `H` is its own centralizer in `G`.

This is a statement only; nothing is proved here. -/
def SemisimpleCentralizerTorusCentralizerStatement : Prop :=
  ∀ {n : ℕ} (G : Subgroup (ComplexGL n)), Algebraic G → IsConnected (G : Set (ComplexGL n)) →
    ∀ s ∈ G, Module.End.IsSemisimple (Matrix.toLin' s.val) →
      ∀ T : Subgroup (ComplexGL n), IsMatrixTorus T →
        (T : Set (ComplexGL n)) ⊆ connectedComponentIn {g | g ∈ G ∧ s * g = g * s} 1 →
        (∀ g ∈ connectedComponentIn {g | g ∈ G ∧ s * g = g * s} 1,
          (∀ t ∈ T, g * t = t * g) → g ∈ T) →
        ∀ g ∈ G, (∀ t ∈ T, g * t = t * g) → g ∈ T

end Langlands.Stabilization.StandardModel
