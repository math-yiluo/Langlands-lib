import Langlands.Stabilization.TwistedElliptic.AmbientClassOrderProof
import Langlands.Stabilization.TwistedElliptic.ConnectedShaFinitenessProof
import Langlands.Stabilization.TwistedElliptic.ConnectedTamagawaStepsProof
import Langlands.Stabilization.TwistedElliptic.IdentityResolutionProof
import Langlands.Stabilization.TwistedElliptic.LocalComponentOrdersProof
import Langlands.Stabilization.TwistedElliptic.OrbitMeasureProof
import Langlands.Stabilization.TwistedElliptic.QuasiTamagawaReduction
import Langlands.Stabilization.TwistedElliptic.StableCovolume

/-! # Tamagawa normalization for stable centralizers -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- The local component ratios determine a unique Haar scale over the connected
Tamagawa measure, and this scale has a unique Tamagawa covolume. -/
theorem quasiTamagawa : QuasiTamagawaStatement.{u} :=
  quasiTamagawaReduction
    (connectedTamagawaReduction connectedShaFiniteness identityResolution ambientClassOrder)
    orbitMeasure (fun hG θ p hp => stableIdentityReductive hG θ p hp)
    localComponentOrders stableCovolume

end Langlands.Stabilization.TwistedElliptic
