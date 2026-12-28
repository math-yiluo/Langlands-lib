import Langlands.Stabilization.TwistedElliptic.EndoscopicPair

/-! # Existence of a model for an admissible torus -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

/-- An admissible maximal torus underlies an endoscopic torus model with
the same subgroup functor over the ground field. -/
def EndoscopicTorusModelStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] (L : QuasiSplitChart F)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ L.group),
    L.Admissible t → ∃ Y : EndoscopicTorus L,
      SubgroupFunctor.range Y.R.t = SubgroupFunctor.range t

end Langlands.Stabilization.TwistedElliptic
