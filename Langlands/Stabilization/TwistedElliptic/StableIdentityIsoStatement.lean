import Langlands.Stabilization.TwistedElliptic.TorusResolution

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Endoscopy.SimultaneousTransfer Centralizer

universe u

/-- Over a field of characteristic zero, the identity components of the stable
and full twisted centralizers are isomorphic over the ambient group. -/
def StableIdentityIsoStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    ∃ e : identityComponent (stable hG θ p) ≅ identityComponent (full hG θ p).group,
      e.hom ≫ identityComponentι (full hG θ p).group ≫ (full hG θ p).hom =
        identityComponentι (stable hG θ p) ≫ stableι hG θ p

end Langlands.Stabilization.TwistedElliptic
