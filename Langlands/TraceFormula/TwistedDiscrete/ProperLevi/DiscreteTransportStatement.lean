import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingTransport
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedSectionModel

/-! # Transport of the continuous sections in the discrete inducing space -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints InducingParabolic

/-- Rational transport and multiplication by an ambient character trivial on the
source invariance group and split component identify the continuous discrete sections
of each prescribed norm. -/
def DiscreteTransportStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (X Y : InducingParabolic D M)
    (τ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G), X.Transport Y τ →
    ∀ χ : AdelicGroupPoints F G →* Circle, Continuous χ →
      (∀ g ∈ RestrictionSplitCentre.canonicalRationalSubgroup F G, χ g = 1) →
      (∀ g ∈ parabolicQuotientSubgroup F X.p X.iU X.l, χ g = 1) →
      (∀ b ∈ RestrictionSplitCentre.canonicalSubgroup F M,
        χ (AdelicGroupPoints.map F M G (X.l ≫ X.p) b) = 1) →
    ∀ (v : AdelicGroupPoints F G → ℂ) (t : ℝ),
      (∃ h : X.Space, X.IsSection h v ∧ ‖h‖ = t) ↔
      (∃ k : Y.Space, Y.IsSection k (transportSection τ χ v) ∧ ‖k‖ = t)

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
