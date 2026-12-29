import Langlands.Stabilization.TwistedElliptic.StableIdentityIsoProof
import Langlands.Stabilization.TwistedElliptic.NeutralReductiveProof

/-! # Reductivity of the stable centralizer's identity component -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- The identity component of the stable twisted centralizer is connected
reductive for a quasi-semisimple point in characteristic zero. -/
theorem stableIdentityReductive : StableIdentityReductiveStatement.{u} :=
  stableIdentityReductive_of_neutral neutralReductive

end Langlands.Stabilization.TwistedElliptic
