import Langlands.Stabilization.TwistedElliptic.StableIdentityReductiveProof
import Langlands.Stabilization.TwistedElliptic.StableToralCentralizerProof
import Langlands.Stabilization.TwistedElliptic.DerivedCoverLiftProof
import Langlands.Stabilization.TwistedElliptic.DerivedCoverMaximalTorusComapProof
import Langlands.Stabilization.TwistedElliptic.TorusClosedQuotientProof
import Langlands.Stabilization.TwistedElliptic.TorusResolutionReduction

/-! # The three-term torus resolution of the stable centralizer quotient -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- Labesse IV.1 gives a resolution with stable ambient torus. The quotient
sequence of every such resolution is exact on geometric points. -/
theorem torusResolution : TorusResolutionStatement.{u} :=
  torusResolution_of_steps stableIdentityReductive stableToralCentralizer
    derivedCoverLift derivedCoverMaximalTorusComap torusClosedQuotient

end Langlands.Stabilization.TwistedElliptic
