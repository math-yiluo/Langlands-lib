import Langlands.Stabilization.TwistedElliptic.EndoscopicPair

/-! # Geometric transport of elliptic special points -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- An elliptic special point admits a torus transporter with toral Galois
discrepancies. For commutative stable centralizer this gives an identification. -/
def EllipticTorusTransportStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}
    (X : SpecialData D), X.Elliptic →
    ∃ (Y : EndoscopicTorus L) (d : Geom L.group),
      Y.Elliptic ∧ (geomChart L.twist).conj d X.point ∈ Y.incl.range ∧
      (∀ σ : Gal F, d⁻¹ * (σ • d) ∈ Y.incl.range) ∧
      (∀ σ : Gal F, (σ • d) * d⁻¹ ∈ L.J X.point) ∧
      ((∀ a ∈ L.I X.point, ∀ b ∈ L.I X.point, a * b = b * a) →
        D.Identifies X.point ((geomChart L.twist).conj d X.point) d)

end Langlands.Stabilization.TwistedElliptic
