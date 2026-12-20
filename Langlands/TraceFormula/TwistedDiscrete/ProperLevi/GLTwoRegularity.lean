import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Weight
import Langlands.Endoscopy.Truncation.PinnedBlocksProof
import Langlands.GroupScheme.GeneralLinearPermutationConjugation

/-! # Regularity on the diagonal Levi of `GL₂` for the ordinary and pinned exchanges -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear Langlands.Endoscopy.Truncation

universe u

/-- The action on all integral diagonal cocharacters agrees with `L` in real
coordinates, and `L - 1` induces a map of determinant `d` modulo the scalar line. -/
structure HasDiagonalDet {R : CommRingCat.{u}}
    (e : groupScheme (Fin 2) R ≅ groupScheme (Fin 2) R)
    (L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (d : ℝ) : Prop where
  cocharacters : ∀ v : Fin 2 → ℤ, ∃ v' : Fin 2 → ℤ,
    diagonalCocharacter (Fin 2) R v ≫ e.hom = diagonalCocharacter (Fin 2) R v' ∧
    L (fun i => (v i : ℝ)) = (fun i => (v' i : ℝ))
  stable : diagonalLine ≤ diagonalLine.comap (L - 1)
  det : quotientDet diagonalLine (L - 1) stable = d

/-- The ordinary exchange and the exchange composed with the pinned involution
are regular. The pinned involution on its own fixes the quotient direction. -/
def GLTwoRegularityStatement : Prop :=
  ∀ R : CommRingCat.{u},
    let w := (groupScheme (Fin 2) R).innerIso (permPoint R (Equiv.swap 0 1))
    let θ := pinnedIso R 2
    HasDiagonalDet w swapCoordinates (-2) ∧
    HasDiagonalDet θ (swapCoordinates ∘ₗ twistTranspose) 0 ∧
    HasDiagonalDet (θ ≪≫ w) twistTranspose (-2)

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
