import Langlands.Stabilization.TwistedElliptic.EndoscopicPair

/-! # Transport of special points into admissible tori -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- A transporter into an admissible torus identifies special points if its
Galois discrepancies act by inner automorphisms of the stable centralizer. -/
def SpecialToralTransportStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}
    (X : SpecialData D) (Y : EndoscopicTorus L) (r y : Geom L.group),
    (geomChart L.twist).conj y X.point = r → r ∈ Y.incl.range →
    (∀ σ : Gal F, ∃ c ∈ L.I X.point, ∀ t ∈ L.I X.point,
      ((σ • y) * y⁻¹) * t * ((σ • y) * y⁻¹)⁻¹ = c * t * c⁻¹) →
    D.Identifies X.point r y

end Langlands.Stabilization.TwistedElliptic
