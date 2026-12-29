import Langlands.Stabilization.TwistedElliptic.RegularWeylTwist

/-! # Lifting ambient Weyl elements to a simply connected group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot EndoscopicTorus TorusResolution

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Lift the Weyl group, element by element, to a simply connected quasi-split group
mapping into the twist-fixed points with a maximal torus as the inverse image of `S`. -/
def WeylLiftStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} (S : EndoscopicTorus L),
    S.Geometric →
    ∃ (D : GroupScheme (Spec (CommRingCat.of F))) (p : Geom D →* Geom L.group),
      IsSimplyConnected D ∧ IsQuasiSplit D ∧
      (∀ (σ : Gal F) g, p (σ • g) = σ • p g) ∧ (∀ g, geomAut L.twist (p g) = p g) ∧
      ∃ (C : CommGroupScheme (Spec (CommRingCat.of F))) (i : C.toGrp ⟶ D),
        IsMaximalTorus i ∧ (∀ t, p t ∈ S.incl.range ↔ t ∈ (onPoints i).range) ∧
        ∀ r ∈ S.weyl, ∃ n : Geom D, S.Carries S (p n) r

/-- It suffices for the regular class construction to lift each Weyl element. -/
def RegularWeylOfLiftStatement : Prop :=
  WeylLiftStatement.{u} → RegularWeylTwistStatement.{u}

end Langlands.Stabilization.TwistedElliptic
