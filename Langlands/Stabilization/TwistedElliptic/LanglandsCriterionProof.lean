import Langlands.Stabilization.TwistedElliptic.CriterionComparison
import Langlands.Stabilization.TwistedElliptic.TrivialObstructionTransporterProof

universe u

namespace Langlands.Stabilization.TwistedElliptic

/-- Langlands' criterion for a global prenorm, Labesse IV.2.2. -/
theorem langlandsCriterion : LanglandsCriterionStatement.{u} :=
  langlandsCriterion_of_comparison trivialObstructionTransporter

end Langlands.Stabilization.TwistedElliptic
