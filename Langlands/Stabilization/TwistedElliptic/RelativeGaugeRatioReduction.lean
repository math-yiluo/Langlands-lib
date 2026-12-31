import Langlands.Stabilization.TwistedElliptic.GaugeQuotient
import Langlands.GroupScheme.Torus.AdditiveInvariant

/-! # Relative gauge ratios from quotient integration and torus additivity -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- It suffices to disintegrate both adelic measures and gauge products along
quotients and to compute additive torus invariants across finite kernels. -/
def RelativeGaugeRatioReductionStatement : Prop :=
  GroupScheme.TorusAdditiveInvariantStatement.{u} →
  CentralTamagawaIntegrationStatement.{u} → CocenterIntegrationStatement.{u} →
  GaugeQuotientStatement.{u} → RelativeGaugeRatioStatement.{u}

end Langlands.Stabilization.TwistedElliptic
