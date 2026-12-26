import Langlands.Stabilization.TwistedElliptic.RationalTransportSteps

/-! # Ambient compatibility from the comparison on transporter classes -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- Comparing relative classes suffices for the comparison of ambient images,
using the right translation laws and the rational correspondence. -/
def RationalAmbientReductionStatement : Prop :=
  ConnectedEnlargementStatement.{u} → AdelicAbelianizationStatement.{u} →
    SpecialSpaceStatement.{u} → SpecialBracketStatement.{u} →
    RationalClassCompatibilityStatement.{u} → RationalAmbientCompatibilityStatement.{u}

end Langlands.Stabilization.TwistedElliptic
