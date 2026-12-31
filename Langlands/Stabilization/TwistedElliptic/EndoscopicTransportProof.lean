import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylStability
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylProof
import Langlands.Stabilization.TwistedElliptic.LiftProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicCorrectionProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicInduced
import Langlands.Stabilization.TwistedElliptic.EndoscopicComposition
import Langlands.Stabilization.TwistedElliptic.WeylTrivialProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicTransportContinuity

/-! # Canonical transport on the abelianized pre-endoscopic complex -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- Geometric comparisons of good pre-indices act functorially by continuous group
isomorphisms on degree-zero adelic classes, with trivial endoscopic Weyl action. -/
theorem endoscopicTransport : EndoscopicTransportStatement.{u} :=
  endoscopicTransport_of_comparison endoscopicWeyl geometricLift correction induced
    endoscopicComposition weylTrivial endoscopicTransportContinuity

end Langlands.Stabilization.TwistedElliptic
