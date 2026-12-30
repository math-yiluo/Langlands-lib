import Langlands.Stabilization.TwistedElliptic.Prenorm
import Langlands.GroupScheme.Lie.BaseChange
import Langlands.GroupScheme.Lie.AffineCoordinates

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic
open GroupScheme
universe u

/-- A finite family of regular twisted class functions separates geometric points
that preserve Borel pairs, up to twisted conjugacy. -/
def TwistedOrbitSeparationStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] (L : QuasiSplitChart F),
    let K := AlgebraicClosure F
    letI := L.reductiveClosure.isAffineHom
    let B := overClosure L.group
    ∃ S : Set (Lie.coordinateAlgebra B), S.Finite ∧
      (∀ (A : Type u) [CommRing A] [Algebra K A] (g p : Lie.AffinePoints B A),
        ∀ s ∈ S, Lie.pointCoordinates B (g⁻¹ * p * (g ≫ L.twistClosure.hom.hom.hom)) s =
          Lie.pointCoordinates B p s) ∧
      ∀ (q r : Geom L.group), Nonempty (L.PreservedPair q) → Nonempty (L.PreservedPair r) →
        (∀ s ∈ S, Lie.pointCoordinates B ((Lie.affineBaseChangeEquiv F K L.group K).symm q) s =
          Lie.pointCoordinates B ((Lie.affineBaseChangeEquiv F K L.group K).symm r) s) →
        ∃ y, (geomChart L.twist).conj y q = r

end Langlands.Stabilization.TwistedElliptic
