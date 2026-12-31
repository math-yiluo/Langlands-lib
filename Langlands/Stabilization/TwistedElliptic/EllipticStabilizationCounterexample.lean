import Langlands.Stabilization.TwistedElliptic.EllipticStabilization

/-! # Failure of simultaneous elliptic stabilization in universe zero -/

namespace Langlands.Stabilization.TwistedElliptic

/-- The simultaneous transfer formulation fails already for fields in `Type`. -/
def EllipticStabilizationCounterexampleStatement : Prop :=
  ¬ EllipticStabilizationStatement.{0}

end Langlands.Stabilization.TwistedElliptic
