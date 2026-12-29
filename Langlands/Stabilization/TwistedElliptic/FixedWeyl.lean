import Langlands.Stabilization.TwistedElliptic.WeylLift

/-! # A quasi-split fixed subgroup realizing the Weyl action -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot EndoscopicTorus TorusResolution

universe u

set_option autoImplicit false

/-- Realize the Weyl action by a quasi-split subgroup fixed by the twist. -/
def FixedWeylStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} (S : EndoscopicTorus L),
    S.Geometric →
    ∃ (H : GroupScheme (Spec (CommRingCat.of F))) (j : H ⟶ L.group),
      IsQuasiSplit H ∧ IsClosedSubgroup j ∧ j ≫ L.twist.hom = j ∧
      ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ H),
        IsMaximalTorus t ∧ (∀ y, onPoints j y ∈ S.incl.range ↔ y ∈ (onPoints t).range) ∧
        ∀ r ∈ S.weyl, ∃ y : Geom H, S.Carries S (onPoints j y) r

/-- Transfer the realization to the simply connected cover of the derived subgroup. -/
def WeylLiftOfFixedStatement : Prop :=
  FixedWeylStatement.{u} → WeylLiftStatement.{u}

end Langlands.Stabilization.TwistedElliptic
