import Langlands.Stabilization.TwistedElliptic.MWRealization

/-! # Lifting in the quasi-split inner case -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

/-- The geometric input to `MW.of_lifting`, independently of the choice of prenorms. -/
def MWLiftingStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
    (A : MW.Frame L) (D : TwistedInnerForm θ L), IsQuasiSplit G → MW.InnerTwist θ →
    MW.Lifting A D

end Langlands.Stabilization.TwistedElliptic
