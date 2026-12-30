import Langlands.Stabilization.TwistedElliptic.EndoscopicPair

/-! # Central descent for a transported torus point -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- If a geometric transporter into an admissible torus has toral Galois
discrepancies, it identifies special points exactly when the target admits
the descent equation with conjugators in the centre of its auxiliary group. -/
def ToralCentralDescentStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}
    (X : SpecialData D) (Y : EndoscopicTorus L) (y : Geom L.group),
    let r := (geomChart L.twist).conj y X.point
    r ∈ Y.incl.range → (∀ σ : Gal F, y⁻¹ * (σ • y) ∈ Y.incl.range) →
      (D.Identifies X.point r y ↔ ∀ σ : Gal F, ∃ b ∈ L.centerJ r,
        σ • r = D.z σ * (geomChart L.twist).conj b r)

end Langlands.Stabilization.TwistedElliptic
