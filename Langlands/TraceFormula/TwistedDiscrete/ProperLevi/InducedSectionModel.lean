import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Operator
import Langlands.TraceFormula.TwistedDiscrete.SelectionNormalization

/-! # Evaluation on the continuous sections of discrete induction -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (X : InducingParabolic D M)

/-- A continuous normalized section whose Iwasawa restriction represents `h` in the
closed discrete inducing space. -/
def IsSection (h : X.Space) (v : AdelicGroupPoints F G → ℂ) : Prop :=
  Continuous v ∧ IsLeftInvariantUnder F G (parabolicQuotientSubgroup F X.p X.iU X.l) v ∧
  IsSplitComponentEquivariant X.p X.l v ∧ X.Represents h v

/-- The full continuous section model with unitary twist `ξ`. The subgroup can be
specified in any presentation, for instance as a transported subgroup on the target. -/
structure IsSectionModel (ξ : AdelicGroupPoints F G →* Circle)
    {ρ : Representation ℂ (AdelicGroupPoints F G) X.Space}
    {Γ : Subgroup (AdelicGroupPoints F G)} (R : Realization ρ Γ) : Prop where
  subgroup : Γ = parabolicQuotientSubgroup F X.p X.iU X.l
  graph : ∀ (h : X.Space) (v : AdelicGroupPoints F G → ℂ),
    (∃ x : R.forms, x.val = h ∧ (R.eval x).val = fun g => (ξ g : ℂ) * v g) ↔ X.IsSection h v
  central : ∀ (x : R.forms) (a : AdelicGroupPoints F M),
    a ∈ RestrictionSplitCentre.canonicalSubgroup F M → ∀ g : AdelicGroupPoints F G,
      let b := AdelicGroupPoints.map F M X.P X.l a
      let z := AdelicGroupPoints.map F X.P G X.p b
      (R.eval x).val (z * g) = (ξ z : ℂ) *
        parameterPower F X.P (halfModulusParameter F X.P) b * (R.eval x).val g

/-- Realized action with the exact continuous section graph and measurable orbits,
indexed by the subgroup used in a proper discrete term. -/
structure RealizedAction (ξ : AdelicGroupPoints F G →* Circle)
    (Γ : Subgroup (AdelicGroupPoints F G)) where
  ρ : Representation ℂ (AdelicGroupPoints F G) X.Space
  right : X.IsRightAction ρ
  R : Realization (characterTwist ρ ξ) Γ
  model : X.IsSectionModel ξ R
  measurable : ∀ (ν : Measure (AdelicGroupPoints F G)) (h : X.Space),
    AEStronglyMeasurable (fun y => Langlands.Analysis.boundedAction (characterTwist ρ ξ)
      (norm_characterTwist right.norm ξ) y h) ν

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic
