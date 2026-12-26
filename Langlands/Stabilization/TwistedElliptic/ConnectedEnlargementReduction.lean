import Langlands.Stabilization.TwistedElliptic.SemiSpecialDescent
import Langlands.Stabilization.TwistedElliptic.TorusResolutionSteps
import Langlands.Stabilization.TwistedElliptic.StableModelGeneration

/-! # Reduction of the connected enlargement of IV.2 to its inputs -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- The descent of the stable centralizer of a semi-special point (Labesse III.4.2), the five
inputs of the torus resolution of IV.1 and the generation of a stable model by its identity
component and the twisted centre (Labesse II.1.4) together imply
`ConnectedEnlargementStatement`. -/
def ConnectedEnlargementReductionStatement : Prop :=
  SemiSpecialDescentStatement.{u} → StableIdentityReductiveStatement.{u} →
    StableToralCentralizerStatement.{u} → DerivedCoverLiftStatement.{u} →
      DerivedCoverMaximalTorusComapStatement.{u} → TorusClosedQuotientStatement.{u} →
        StableModelGenerationStatement.{u} → ConnectedEnlargementStatement.{u}

end Langlands.Stabilization.TwistedElliptic
