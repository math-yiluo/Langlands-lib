import Langlands.Stabilization.TwistedElliptic.InnerCanonicalReduction
import Langlands.Stabilization.TwistedElliptic.InnerAlignmentProof
import Langlands.Stabilization.TwistedElliptic.InnerCorrectionProof
import Langlands.Stabilization.TwistedElliptic.InducedTransportProof
import Langlands.Stabilization.TwistedElliptic.InnerHomotopyProof
import Langlands.Stabilization.TwistedElliptic.InducedBijective
import Langlands.Stabilization.TwistedElliptic.InnerContinuityProof

/-! # Canonical inner comparison of relative adelic classes -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

theorem innerCanonical : InnerCanonicalStatement.{u} :=
  innerCanonicalReduction innerAlignment innerCorrection TorusResolution.inducedTransport
    innerHomotopy TorusResolution.inducedBijective innerContinuity

end Langlands.Stabilization.TwistedElliptic
