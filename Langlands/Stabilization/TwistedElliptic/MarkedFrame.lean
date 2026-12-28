import Langlands.Stabilization.TwistedElliptic.MarkedTorusSteps

/-! # Geometric marking before the choice of a dual point -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot EndoscopicTorus Adelic TorusResolution

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace MarkedIndex

variable {F : Type u} [Field F] {L : QuasiSplitChart F}

/-- A comparison of full and quotient tori over the algebraic closure, with their twists
and the absolute root and coroot pairs. -/
structure Frame (T S : EndoscopicTorus L) where
  t : geometric T.R.T ≅ geometric S.R.T
  e : geometric T.coinv ≅ geometric S.coinv
  twist : geomTorusMap T.twistT.hom ≫ t.hom = t.hom ≫ geomTorusMap S.twistT.hom
  norm : geomTorusMap T.norm ≫ e.hom = t.hom ≫ geomTorusMap S.norm
  roots : ∀ p, p ∈ pairs L.quasiSplit.isConnectedReductive T.R.t ↔
    (t.inv ≫ p.1, p.2 ≫ t.hom) ∈ pairs L.quasiSplit.isConnectedReductive S.R.t

end MarkedIndex

/-- A geometric marking with the action on the two tori specified algebraically. -/
def MarkedFrameStatement : Prop :=
  EndoscopicPairStatement.{u} →
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} (A : EllipticEndoscopy L)
    (U : CommGroupScheme (Spec (CommRingCat.of F))) (i : U.toGrp ⟶ A.M.group),
    A.EllipticTorus i → ∃ (T : EndoscopicTorus L) (B : MarkedIndex.Frame T A.I.T)
      (w : T.Target ≃* A.I.T.Target) (f : T.coinv.toGrp ≅ U.toGrp),
      (∀ a, atGeom (CommGroupScheme.groupHom B.e.hom) a = w a) ∧
      (∃ x, T.Carries A.I.T x w) ∧
      (∀ p, p ∈ pairs A.M.reductive (f.hom ≫ i) ↔
        (B.e.inv ≫ p.1, p.2 ≫ B.e.hom) ∈ pairs A.M.reductive A.H.i) ∧
      ∃ y : Geom A.M.group, ∀ a, onPoints (f.hom ≫ i) a = y * A.M.incl (w a) * y⁻¹

/-- Passage from geometric marking to an elliptic index and its matching dual point. -/
def MarkedFrameReductionStatement : Prop :=
  MarkedFrameStatement.{u} → MarkedIndexStatement.{u}

end Langlands.Stabilization.TwistedElliptic
