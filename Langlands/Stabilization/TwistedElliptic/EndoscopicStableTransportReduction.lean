import Langlands.Stabilization.TwistedElliptic.EndoscopicOrbitalParts
import Langlands.Stabilization.TwistedElliptic.SpecialMeasure

/-! # Reducing transport across stable origins to the special measure comparison -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- The special transporter normalization implies transport of the normalized
endoscopic cosets with equality of the signs and of the charted endpoints. -/
def EndoscopicStableTransportReductionStatement : Prop :=
  SpecialMeasureStatement.{u} → EndoscopicStableTransportStatement.{u}

end Langlands.Stabilization.TwistedElliptic
