import Langlands.Stabilization.StandardModel.MatrixTorusConjugacy
import Langlands.Group.DiagonalTorusRoots

/-! # Statement: a subgroup containing a maximal torus and all root subgroups is everything -/

noncomputable section

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter

set_option autoImplicit false

open Langlands.Group.DiagonalTorusLie (IsCurveRoot)

/-- Let `G ⊆ GL_n(ℂ)` be a Zariski-closed subgroup, connected in the classical topology and
with no nontrivial normal subgroup of unipotent elements, and let `j` be an injective
diagonalizable embedding of the complex torus with character lattice `X` into a subgroup
`H ≤ G`, whose image is its own centralizer in `G`. If every root of `G` for `j` is a root
of `H` for `j`, then `H = G`.

This is a statement only; nothing is proved here. -/
def MatrixRootSubgroupGenerationStatement : Prop :=
  ∀ {n : ℕ} (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (G H : Subgroup (ComplexGL n)), Algebraic G → IsConnected (G : Set (ComplexGL n)) →
    (∀ N : Subgroup G, N.Normal → (∀ g ∈ N, IsNilpotent (g.val.val - 1)) → N = ⊥) →
    H ≤ G → ∀ j : (Multiplicative X →* ℂˣ) →* ComplexGL n, Function.Injective j →
      j.range ≤ H →
      (∃ (p : ComplexGL n) (w : Fin n → X), ∀ z,
        (p * j z * p⁻¹).val = Matrix.diagonal (fun i => (z (Multiplicative.ofAdd (w i)) : ℂ))) →
      G ⊓ Subgroup.centralizer (j.range : Set (ComplexGL n)) = j.range →
      (∀ x, IsCurveRoot G j x → IsCurveRoot H j x) → H = G

end Langlands.Stabilization.StandardModel
