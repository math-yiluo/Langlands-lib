import Langlands.Stabilization.TwistedElliptic.OrbitalSign

/-! # Quasi-splitness of the neutral fixed group of a pinned twist -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

/-- The identity component of the fixed group of the twist in a quasi-split
chart is itself quasi-split over the ground field. -/
def PinnedNeutralQuasiSplitStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] (L : QuasiSplitChart F),
    IsQuasiSplit (OrbitalSign.neutral L.twist 1 L.quasiSplit.isConnectedReductive)

end Langlands.Stabilization.TwistedElliptic
