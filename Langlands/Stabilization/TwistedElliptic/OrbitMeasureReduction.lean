import Langlands.Stabilization.TwistedElliptic.OrbitMeasure

/-! # Orbit measures from reductivity of the stable identity component -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer

universe u

/-- If, over every number field, the identity component of the stable centralizer of a
rational quasi-semisimple twisted point is connected reductive, then
`OrbitMeasureStatement` holds. -/
def OrbitMeasureReductionStatement : Prop :=
  (∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
      (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
      IsQuasiSemisimple θ p → IsConnectedReductive (identityComponent (stable hG θ p))) →
    OrbitMeasureStatement.{u}

end Langlands.Stabilization.TwistedElliptic
