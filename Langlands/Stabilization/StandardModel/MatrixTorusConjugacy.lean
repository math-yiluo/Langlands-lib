import Langlands.Stabilization.StandardModel.SigmaData

/-! # Conjugacy of maximal tori in connected matrix groups -/

noncomputable section

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter

set_option autoImplicit false

/-- A torus in `GL_n(ℂ)`: the image of an algebraic homomorphism `(ℂˣ)^r → GL_n(ℂ)` which is
diagonal after conjugation by `p`, with diagonal entries the characters
`t ↦ ∏ k, t k ^ a i k`. -/
def IsMatrixTorus {n : ℕ} (S : Subgroup (ComplexGL n)) : Prop :=
  ∃ (r : ℕ) (p : ComplexGL n) (a : Fin n → Fin r → ℤ), ∀ g : ComplexGL n,
    g ∈ S ↔ ∃ t : Fin r → ℂˣ,
      (p * g * p⁻¹).val = Matrix.diagonal (fun i => ((∏ k, t k ^ a i k : ℂˣ) : ℂ))

/-- `S` is a maximal torus of `G`: a torus contained in `G` and not properly contained in another
torus contained in `G`. -/
def IsMaximalMatrixTorus {n : ℕ} (G S : Subgroup (ComplexGL n)) : Prop :=
  IsMatrixTorus S ∧ S ≤ G ∧
    ∀ U : Subgroup (ComplexGL n), IsMatrixTorus U → S ≤ U → U ≤ G → U = S

/-- Maximal tori of a Zariski-closed subgroup of `GL_n(ℂ)` that is connected in the classical
topology are conjugate under the subgroup. -/
def MatrixMaximalTorusConjugacyStatement : Prop :=
  ∀ {n : ℕ} (G : Subgroup (ComplexGL n)), Algebraic G → IsConnected (G : Set (ComplexGL n)) →
    ∀ S S' : Subgroup (ComplexGL n), IsMaximalMatrixTorus G S → IsMaximalMatrixTorus G S' →
      ∃ g ∈ G, ∀ s : ComplexGL n, s ∈ S ↔ g * s * g⁻¹ ∈ S'

end Langlands.Stabilization.StandardModel
