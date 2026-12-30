import Langlands.Stabilization.TwistedElliptic.AmbientClassOrderProof
import Langlands.Stabilization.TwistedElliptic.ConnectedShaFinitenessProof
import Langlands.Stabilization.TwistedElliptic.ConnectedTamagawaStepsProof
import Langlands.Stabilization.TwistedElliptic.IdentityResolutionProof

/-! # The cohomological covolume of a connected reductive group -/

universe u

namespace Langlands.Stabilization.TwistedElliptic

/-- The cohomological order is independent of the resolution and determines a
unique Haar measure by its covolume, as in Labesse (2001), Corollary 3.6. -/
theorem connectedTamagawa : ConnectedTamagawaStatement.{u} :=
  connectedTamagawaReduction connectedShaFiniteness identityResolution ambientClassOrder

end Langlands.Stabilization.TwistedElliptic
