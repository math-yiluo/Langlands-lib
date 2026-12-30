import Langlands.Stabilization.TwistedElliptic.EndoscopicPair

/-! # The obstruction to identification after torus translation -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- A right translation of a torus transporter identifies special points
exactly when the adjusted discrepancies factor inside the original torus. -/
def ToralIdentificationCriterionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}
    (X : SpecialData D) (Y : EndoscopicTorus L) (d : Geom L.group),
    let r := (geomChart L.twist).conj d X.point
    r ∈ Y.incl.range → (∀ σ : Gal F, d⁻¹ * (σ • d) ∈ Y.incl.range) →
    ∀ t ∈ Y.incl.range,
      D.Identifies X.point ((geomChart L.twist).conj (d * t) X.point) (d * t) ↔
        ∀ σ : Gal F, ∃ c ∈ L.I r, c ∈ Y.incl.range ∧
          c⁻¹ * (d⁻¹ * (σ • d) * (σ • t) * t⁻¹) ∈ L.centerJ r

end Langlands.Stabilization.TwistedElliptic
