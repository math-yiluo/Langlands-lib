import Langlands.Stabilization.TwistedElliptic.EndoscopicPairTransport
import Langlands.Stabilization.TwistedElliptic.AdmissibleTriple

/-! # Extension of an identified elliptic class to a triple -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global GaloisH1

universe u

/-- The auxiliary inputs for extension at a single identified representative.
These include character transport along identifications and omit universal
existence of identified toral representatives. -/
structure AdmissibleTriple.TransportInputs : Prop where
  pairs : SpecialPairsStatement.{u}
  adelic : AdelicCoefficientStatement.{u}
  duality : GeometricCharacterStatement.{u}
  roots : EndoscopicRootsStatement.{u}
  preTorus : PreTorusStatement.{u}
  preCharacter : PreCharacterStatement.{u}
  space : EndoscopicSpaceStatement.{u}
  restriction : EndoscopicRestrictionStatement.{u}
  enlargement : ConnectedEnlargementStatement.{u}
  measure : SpecialMeasureStatement.{u}

/-- With the auxiliary inputs, a pair extends up to equivalence exactly when
its class has an identified elliptic toral representative. The transporter,
representative and torus can all be prescribed. -/
def AdmissibleTripleTransportStatement : Prop :=
  (AdmissibleTriple.Inputs.{u} ↔
    AdmissibleTriple.TransportInputs.{u} ∧ EllipticTorusIdentificationStatement.{u}) ∧
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} (_hG : IsConnectedReductive G)
    {θ : G ≅ G} {D : TwistedInnerForm θ L} (_H : AdmissibleTriple.TransportInputs.{u})
    (P : AdmissiblePair D), P.base.Elliptic →
    (∀ (T : EndoscopicTorus L) (r y : Geom L.group), T.Elliptic →
      D.Identifies P.base.point r y → r ∈ T.incl.range →
        ∃ U : AdmissibleTriple D,
          P.Carries U.pair y ∧ U.pair.base.point = r ∧ U.A.E.torus = T) ∧
    ((∃ U : AdmissibleTriple D, P.Equivalent U.pair) ↔ P.base.HasIdentifiedTorus) ∧
    ((∀ a ∈ L.I P.base.point, ∀ b ∈ L.I P.base.point, a * b = b * a) →
      ∃ U : AdmissibleTriple D, P.Equivalent U.pair)

end Langlands.Stabilization.TwistedElliptic
