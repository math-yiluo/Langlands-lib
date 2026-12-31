import Langlands.Stabilization.TwistedElliptic.MarkedFrame

/-! # Local data for changing the marked torus -/

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot EndoscopicTorus Adelic TorusResolution

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Torus models and their geometry for a single quasi-split chart. -/
def MarkedIndex.TorusData {F : Type u} [Field F] (L : QuasiSplitChart F) : Prop :=
  (∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ L.group),
    L.Admissible t → ∃ Y : EndoscopicTorus L,
      SubgroupFunctor.range Y.R.t = SubgroupFunctor.range t) ∧
  ∀ Y : EndoscopicTorus L, Y.Geometric

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}

theorem MarkedIndex.torusData_of_pair (ht : EndoscopicPairStatement.{u}) :
    MarkedIndex.TorusData L :=
  ⟨(ht L).1, (ht L).2.1⟩

namespace EllipticEndoscopy

/-- The frame and comparison maps in `MarkedFrameStatement` for one embedding. -/
def HasMarkedFrame (A : EllipticEndoscopy L) {U : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : U.toGrp ⟶ A.M.group) : Prop :=
  ∃ (T : EndoscopicTorus L) (B : MarkedIndex.Frame T A.I.T)
    (w : T.Target ≃* A.I.T.Target) (f : T.coinv.toGrp ≅ U.toGrp),
    (∀ a, atGeom (CommGroupScheme.groupHom B.e.hom) a = w a) ∧
    (∃ x, T.Carries A.I.T x w) ∧
    (∀ p, p ∈ pairs A.M.reductive (f.hom ≫ i) ↔
      (B.e.inv ≫ p.1, p.2 ≫ B.e.hom) ∈ pairs A.M.reductive A.H.i) ∧
    ∃ y : Geom A.M.group, ∀ a, onPoints (f.hom ≫ i) a = y * A.M.incl (w a) * y⁻¹

/-- The index, comparison and matching lift in `MarkedIndexStatement` for one embedding. -/
def HasMarkedIndex (A : EllipticEndoscopy L) {U : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : U.toGrp ⟶ A.M.group) : Prop :=
  ∃ (I : PreIndex L) (w : I.TorusMap A.I), I.Good ∧ I.Related A.I w ∧
    (∃ b : I.Lift A.I w, ∀ ν, ∃ ν', b.MatchesFixed ν ν' ∧ I.κ.val (ofAdd ν) = A.I.κ.val (ofAdd ν')) ∧
    ∃ f : I.T.coinv.toGrp ≅ U.toGrp,
      pairs A.M.reductive (f.hom ≫ i) = I.T.endoPairs I.κ ∧
      ∃ y : Geom A.M.group, ∀ a, onPoints (f.hom ≫ i) a = y * A.M.incl (w a) * y⁻¹

end EllipticEndoscopy

end Langlands.Stabilization.TwistedElliptic
