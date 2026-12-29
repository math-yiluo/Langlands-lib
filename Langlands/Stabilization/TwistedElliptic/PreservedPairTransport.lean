import Langlands.Stabilization.TwistedElliptic.RegularPrenorm

/-! # Comparing two preserved Borel pairs -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- A geometric conjugator between the pairs transports the twisted point
into the reference torus. Its Galois discrepancies normalize that torus
and have twist-invariant classes modulo the torus. -/
def PreservedPairTransportStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} {q : Geom L.group}
    (P : L.PreservedPair q) (Q : L.PreservedPair 1), L.SemiSpecial q →
    (∀ (σ : Gal F) (t : Geom L.group), σ • t ∈ L.pairTorus q P ↔ t ∈ L.pairTorus q P) →
    (∀ (σ : Gal F) (t : Geom L.group), σ • t ∈ L.pairTorus 1 Q ↔ t ∈ L.pairTorus 1 Q) →
    ∃ y : Geom L.group, (geomChart L.twist).conj y q ∈ L.pairTorus 1 Q ∧
      (∀ z : Geom L.group, y * z * y⁻¹ ∈ L.pairTorus q P ↔ z ∈ L.pairTorus 1 Q) ∧
      ∀ σ : Gal F, let n := y⁻¹ * (σ • y)
        (∀ z : Geom L.group, n * z * n⁻¹ ∈ L.pairTorus 1 Q ↔ z ∈ L.pairTorus 1 Q) ∧
        n⁻¹ * geomAut L.twist n ∈ L.pairTorus 1 Q

end Langlands.Stabilization.TwistedElliptic
