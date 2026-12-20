import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZero
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Operator
import Langlands.TraceFormula.TwistedDiscrete.SelectionNormalization

/-! # Equivariance of the standard global operator on completed induction -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.Global

/-- The continued operator at zero intertwines right translations, also after
both actions are multiplied by the same unitary character. -/
def StandardAtZeroActionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {D : InductionData F G} (X Y : InducingParabolic D M), X.Compatible Y →
    ∀ (ρX : Representation ℂ (AdelicGroupPoints F G) X.Space)
      (ρY : Representation ℂ (AdelicGroupPoints F G) Y.Space),
      X.IsRightAction ρX → Y.IsRightAction ρY →
      ∀ T : X.Space ≃ₗᵢ[ℂ] Y.Space,
        X.IsStandardAtZero Y (T : X.Space →L[ℂ] Y.Space) →
        IsIntertwiner ρX ρY T ∧ ∀ ξ : AdelicGroupPoints F G →* Circle,
          IsIntertwiner (characterTwist ρX ξ) (characterTwist ρY ξ) T

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
