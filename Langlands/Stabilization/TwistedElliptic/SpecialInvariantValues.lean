import Langlands.Stabilization.TwistedElliptic.AdelicPrenorm
import Langlands.Stabilization.TwistedElliptic.SplitCentre
import Langlands.GroupScheme.Lie.AffineCoordinates

/-! # Values of a geometric invariant on special prenorms -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global

universe u

/-- A twisted conjugation invariant over the algebraic closure takes only
finitely many values on special prenorms locally everywhere of points
bounded modulo the positive twisted centre. -/
def SpecialInvariantValuesStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L), SplitRegular θ →
    ∀ Ω : Set (AdelicGroupPoints F G), IsCompact Ω →
    let K := AlgebraicClosure F
    let B := overClosure L.group
    letI := L.reductiveClosure.isAffineHom
    ∀ s : Lie.coordinateAlgebra B,
      (∀ (A : Type u) [CommRing A] [Algebra K A] (g p : Lie.AffinePoints B A),
        Lie.pointCoordinates B (g⁻¹ * p * (g ≫ L.twistClosure.hom.hom.hom)) s =
          Lie.pointCoordinates B p s) →
      ((fun r : Geom L.group =>
          Lie.pointCoordinates B ((Lie.affineBaseChangeEquiv F K L.group K).symm r) s) ''
        {r | ∃ (N : StableModel L r) (W : TorusResolution N.i) (Y : Enlargement N W)
          (z : positiveTwistedCentre θ) (d : AdelicGroupPoints F G),
          z.val * d ∈ Ω ∧ Y.LocallyEverywhere D d}).Finite

end Langlands.Stabilization.TwistedElliptic
