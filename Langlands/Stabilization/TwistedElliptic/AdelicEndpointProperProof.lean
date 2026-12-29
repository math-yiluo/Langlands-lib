import Langlands.Stabilization.TwistedElliptic.FiniteTwistedEndpointProof

/-! # Properness on the full adelic coset space -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- The twisted endpoint is proper for each admissible coset topology. -/
theorem adelicEndpointProper : AdelicEndpointProperStatement.{u} :=
  adelicEndpoint_of_finite finiteTwistedEndpoint

end Langlands.Stabilization.TwistedElliptic
