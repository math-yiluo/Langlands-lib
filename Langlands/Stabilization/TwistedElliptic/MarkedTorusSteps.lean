import Langlands.Stabilization.TwistedElliptic.EndoscopicEquivalenceSteps

/-! # Geometric and cohomological inputs for varying the marked torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 GeometricRoot EndoscopicTorus Adelic TorusResolution

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}

/-- The geometric map of the covering tori takes one fixed cocharacter to the other. -/
def PreIndex.Lift.MatchesFixed {I J : PreIndex L} {w : I.TorusMap J} (b : I.Lift J w)
    (ν : X I.T.Usc) (ν' : X J.T.Usc) : Prop :=
  CommGroupScheme.groupHom (ν ≫ geomTorusMap I.T.j) ≫ b.b.hom =
    CommGroupScheme.groupHom (ν' ≫ geomTorusMap J.T.j)

/-- Transfer of the prescribed marking to an admissible torus, with the geometric
character pulled back on fixed cocharacters. -/
def MarkedIndexStatement : Prop :=
  EndoscopicPairStatement.{u} → EndoscopicTransportStatement.{u} →
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} (A : EllipticEndoscopy L)
    (U : CommGroupScheme (Spec (CommRingCat.of F))) (i : U.toGrp ⟶ A.M.group),
    A.EllipticTorus i → ∃ (I : PreIndex L) (w : I.TorusMap A.I), I.Good ∧ I.Related A.I w ∧
      (∃ b : I.Lift A.I w, ∀ ν, ∃ ν', b.MatchesFixed ν ν' ∧ I.κ.val (ofAdd ν) = A.I.κ.val (ofAdd ν')) ∧
      ∃ f : I.T.coinv.toGrp ≅ U.toGrp,
        pairs A.M.reductive (f.hom ≫ i) = I.T.endoPairs I.κ ∧
        ∃ y : Geom A.M.group, ∀ a, onPoints (f.hom ≫ i) a = y * A.M.incl (w a) * y⁻¹

/-- After passage to the pre-endoscopic complexes, the canonical transport
identifies the two fixed-torus arrows on matching Tate classes. -/
def FixedTateTransportStatement : Prop :=
  GeometricCharacterStatement.{u} → PreCharacterStatement.{u} →
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} (I J : PreIndex L),
    I.Good → J.Good → ∀ (w : I.TorusMap J) (C : I.Space ≃ₜ* J.Space),
    I.Transports J w C → ∀ (b : I.Lift J w) ν ν', b.MatchesFixed ν ν' →
    ∀ c d, TateImage I.T.Usc ν c → TateImage J.T.Usc ν' d →
      C (toPre I.P (I.T.fromFixed c)) = toPre J.P (J.T.fromFixed d)

/-- Pullback of the descended character connects the geometric and adelic comparisons. -/
def MarkedTorusReductionStatement : Prop :=
  EndoscopicPairStatement.{u} → GeometricCharacterStatement.{u} → PreCharacterStatement.{u} →
    EndoscopicTransportStatement.{u} →
    MarkedIndexStatement.{u} → FixedTateTransportStatement.{u} → MarkedTorusStatement.{u}

end Langlands.Stabilization.TwistedElliptic
