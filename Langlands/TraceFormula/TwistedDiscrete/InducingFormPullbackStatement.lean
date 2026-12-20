import Langlands.TraceFormula.TwistedDiscrete.ShiftedSection
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic

/-! # Transport of square-integrable inducing forms for the canonical quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedDiscrete

open Global Global.RestrictionSplitCentre ProperLevi

set_option autoImplicit false

/-- Pullback transports the square-integrable automorphic forms themselves
when the group, Levi, radical and compact data correspond and the ambient
character descends to the canonical quotient. -/
def InducingFormPullbackStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G M N : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    [IsAffine N.X.left] [LocallyOfFiniteType N.X.hom]
    {D D' : InductionData F G} (X : InducingParabolic D M) (Y : InducingParabolic D' N)
    (τ : G ≅ G) (e : Y.P ≅ X.P) (m : N ≅ M) (u : Y.U ≅ X.U),
    e.hom ≫ X.p = Y.p ≫ τ.inv → Y.l ≫ e.hom = m.hom ≫ X.l →
    Y.iU ≫ e.hom = u.hom ≫ X.iU →
    (∀ g, AdelicGroupPoints.map F G G τ.inv g ∈ D.K ↔ g ∈ D'.K) →
    ∀ χ : AdelicGroupPoints F G →* Circle, Continuous χ →
    (∀ g ∈ canonicalRationalSubgroup F G, χ g = 1) →
    ∀ v : AdelicGroupPoints F G → ℂ,
      X.IsForm v ↔ Y.IsForm (packetPullback τ χ v)

end Langlands.TraceFormula.TwistedDiscrete
