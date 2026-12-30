import Langlands.Stabilization.TwistedElliptic.SpecialIndexReductionProof
import Langlands.Stabilization.TwistedElliptic.InnerCorrectionProof
import Langlands.Stabilization.TwistedElliptic.InducedTransportProof
import Langlands.Stabilization.TwistedElliptic.InnerHomotopyProof

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- Finiteness, trivial stable transport and the two component bijections for the special index. -/
theorem specialIndex : SpecialIndexStatement.{u} :=
  specialIndexReduction innerCorrection TorusResolution.inducedTransport innerHomotopy

end Langlands.Stabilization.TwistedElliptic
