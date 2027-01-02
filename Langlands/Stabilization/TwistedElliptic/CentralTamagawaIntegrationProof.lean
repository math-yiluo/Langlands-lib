import Langlands.Stabilization.TwistedElliptic.CentralTamagawaIntegrationReductionProof
import Langlands.Stabilization.TwistedElliptic.CentralTamagawaIndexProof

/-! # Connected Tamagawa integration along a central torus quotient -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- Averaging over the torus and extending by zero preserves the integral
for the connected cohomological normalization on all three groups. -/
theorem centralTamagawaIntegration : CentralTamagawaIntegrationStatement.{u} :=
  centralTamagawaIntegrationReduction centralTamagawaIndex

end Langlands.Stabilization.TwistedElliptic
