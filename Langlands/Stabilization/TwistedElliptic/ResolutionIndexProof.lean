import Langlands.Stabilization.TwistedElliptic.RelativeLiftProof

/-! # Independence of the degree-one index from the torus resolution -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- The degree-one cokernel for the stable centralizer of a quasi-semisimple
point has the same order in every torus resolution. -/
theorem resolutionIndex : ResolutionIndexStatement.{u} :=
  resolutionIndex_of_relativeLift relativeLift

end Langlands.Stabilization.TwistedElliptic
