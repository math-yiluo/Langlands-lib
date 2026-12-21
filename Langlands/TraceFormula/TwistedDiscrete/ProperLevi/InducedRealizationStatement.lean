import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedSectionModel
import Langlands.TraceFormula.TwistedDiscrete.SelectionNormalization

/-! # The right action and evaluation on the discrete inducing Hilbert space -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Analysis

/-- Existence of the right action at zero and the continuous section model for any
such action, with the same unitary twist on the action and the functions. -/
def InducedRealizationStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (X : InducingParabolic D M),
    (∀ v, X.IsForm v → ∃ h, X.IsSection h v) ∧
    (∃ ρ, X.IsRightAction ρ) ∧
    ∀ {ρ}, X.IsRightAction ρ →
      ∀ (ξ : AdelicGroupPoints F G →* Circle), Continuous ξ →
      ∀ (Γ : Subgroup (AdelicGroupPoints F G)), Γ = parabolicQuotientSubgroup F X.p X.iU X.l →
      (∀ x ∈ Γ, ξ x = 1) →
      (∃ R : Realization (characterTwist ρ ξ) Γ, X.IsSectionModel ξ R) ∧
      ∃ hρ : ∀ y h, ‖characterTwist ρ ξ y h‖ = ‖h‖,
        (∀ h, Continuous (fun y => characterTwist ρ ξ y h)) ∧
        ∀ (ν : Measure (AdelicGroupPoints F G)) (h : X.Space),
          AEStronglyMeasurable (fun y => boundedAction (characterTwist ρ ξ) hρ y h) ν

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
