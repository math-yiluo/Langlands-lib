import Langlands.Stabilization.TwistedElliptic.AmbientClassFiniteProof
import Langlands.Stabilization.TwistedElliptic.EllipticComparisonProof
import Langlands.Stabilization.TwistedElliptic.RelativeLiftProof

/-! # Finiteness and independence of the twisted elliptic index -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- The degree-one cokernel is finite at quasi-semisimple points, and its
order is independent of the elliptic point and the torus resolution. -/
theorem ellipticIndex : EllipticIndexStatement.{u} :=
  ellipticIndexStatement_of_inputs
    ⟨ambientClassFinite, resolutionIndex_of_relativeLift relativeLift, ellipticComparison⟩

end Langlands.Stabilization.TwistedElliptic
