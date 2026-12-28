import Langlands.Stabilization.TwistedElliptic.SpecialIndex
import Langlands.Stabilization.TwistedElliptic.InnerComparison

/-! # Inputs for trivial transport by the stable centralizer -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- The special index comparisons follow from existence of corrections,
existence of induced transports and independence up to homotopy. -/
def SpecialIndexReductionStatement : Prop :=
  InnerCorrectionStatement.{u} → TorusResolution.InducedTransportStatement.{u} →
    InnerHomotopyStatement.{u} → SpecialIndexStatement.{u}

end Langlands.Stabilization.TwistedElliptic
