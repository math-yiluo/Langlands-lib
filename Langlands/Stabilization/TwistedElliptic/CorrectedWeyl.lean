import Langlands.Stabilization.TwistedElliptic.CorrectedEllipticStabilization

/-! # The centralizer Weyl criterion at a rational lift -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Corrected GaloisH1

universe u

/-- A stabilizing normalizer lies in the stable centralizer exactly when its
conorm action belongs to the endoscopic centralizer Weyl group at the mark. -/
def CorrectedWeylStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) (ω : Character G) (v : Lift (hG := hG) D ω)
    (x : Geom L.group) (w : MulAut v.A.I.T.Target),
    (geomChart L.twist).conj x v.a.X.point = v.a.X.point → v.A.I.T.Carries v.A.I.T x w →
      (x ∈ L.I v.a.X.point ↔ w ∈ v.A.centralWeyl v.a.c)

end Langlands.Stabilization.TwistedElliptic
