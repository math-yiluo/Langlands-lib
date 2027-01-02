import Langlands.Stabilization.TwistedElliptic.CorrectedEllipticStabilization

/-! # Orbital data for stable classes linked to rational lifts -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Corrected

universe u

/-- Every point linked to a rational lift admits normalized orbital data. -/
def CorrectedOrbitsStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) (ω : Character G) (v : Lift (hG := hG) D ω)
    (B : EllipticEndoscopy L) (q : B.M.FPoints D), v.Links B q → Nonempty (B.OrbitalData D q)

end Langlands.Stabilization.TwistedElliptic
