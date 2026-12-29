import Langlands.Stabilization.TwistedElliptic.AdmissibleWeylTwist
import Langlands.GroupScheme.Rational.QuasiSplitSteinbergQuotientStatement

/-! # Realizing a Weyl discrepancy on a regular conjugacy class -/

noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot EndoscopicTorus TorusResolution

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Realize the prescribed Weyl action using conjugators of a strongly regular point
in a simply connected quasi-split group. The conjugators need no cocycle condition. -/
def RegularWeylTwistStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} (S : EndoscopicTorus L),
    S.Geometric → ∀ (U : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus U.toGrp →
    ∀ (u : geometric U ≅ geometric S.coinv),
    let w := geomIso (CommGroupScheme.groupIso u)
    (∀ σ : Gal F, ∃ r ∈ S.weyl, ∀ a, r (σ • w a) = w (σ • a)) →
    ∃ (D : GroupScheme (Spec (CommRingCat.of F))) (p : Geom D →* Geom L.group),
      IsSimplyConnected D ∧ IsQuasiSplit D ∧
      (∀ (σ : Gal F) g, p (σ • g) = σ • p g) ∧ (∀ g, geomAut L.twist (p g) = p g) ∧
      ∃ (C : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure F)))) (j : C ⟶ overClosure D)
        (z : Geom D), IsTorus C ∧ IsClosedSubgroup j ∧
        (∀ {Z : Over (Spec (CommRingCat.of (AlgebraicClosure F)))} (c : Z ⟶ (overClosure D).X),
          c * (toUnit Z ≫ (geomEquiv D).symm z) = (toUnit Z ≫ (geomEquiv D).symm z) * c →
          ∃ s : Z ⟶ C.X, s ≫ j.hom.hom = c) ∧
        (∀ t : Geom D, t * z = z * t → p t ∈ S.incl.range) ∧
        ∀ σ : Gal F, ∃ n : Geom D, n * (σ • z) * n⁻¹ = z ∧
          ∃ r, S.Carries S (p n) r ∧ ∀ a, r (σ • w a) = w (σ • a)

/-- Reduction of realization by a twist-fixed conjugator to a regular conjugacy class. -/
def RegularWeylReductionStatement : Prop :=
  RegularWeylTwistStatement.{u} → AdmissibleWeylTwistStatement.{u}

end Langlands.Stabilization.TwistedElliptic
