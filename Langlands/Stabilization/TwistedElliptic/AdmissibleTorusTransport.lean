import Langlands.Stabilization.TwistedElliptic.FixedWeyl

/-! # Transporting a preserved torus to an admissible torus -/

open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- The whole preserved torus is identified over the base on geometric
points, and the twisted transform belongs to the admissible torus. -/
def AdmissibleTorusTransportStatement : Prop :=
  FixedWeylStatement.{u} →
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} {q : Geom L.group}
    (P : L.PreservedPair q), L.SemiSpecial q →
    (∀ (σ : Gal F) (z : Geom L.group), σ • z ∈ L.pairTorus q P ↔ z ∈ L.pairTorus q P) →
    ∃ (Y : EndoscopicTorus L) (d : Geom L.group),
      (geomChart L.twist).conj d q ∈ Y.incl.range ∧
      (∀ σ : Gal F, d⁻¹ * (σ • d) ∈ Y.incl.range) ∧
      ∀ z : Geom L.group, d * z * d⁻¹ ∈ L.pairTorus q P ↔ z ∈ Y.incl.range

end Langlands.Stabilization.TwistedElliptic
