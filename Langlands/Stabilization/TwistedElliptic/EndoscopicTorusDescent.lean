import Langlands.Stabilization.TwistedElliptic.EndoscopicPair

/-! # Toral descent for a special point in an admissible torus

This is the pointwise consequence of Labesse III.4.4 used in the
rationality of the conorm in IV.3.
-/

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- The descent equation of a special point in the given torus can be
realized by conjugators in that torus. -/
def EndoscopicTorusDescentStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} (D : TwistedInnerForm θ L)
    (Y : EndoscopicTorus L) (x : Y.Points),
    D.IsSpecialPoint (Y.incl x) → Y.ToralDescent D x

end Langlands.Stabilization.TwistedElliptic
