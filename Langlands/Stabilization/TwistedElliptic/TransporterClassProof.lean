import Langlands.Stabilization.TwistedElliptic.TransporterClassConcrete
import Langlands.Stabilization.TwistedElliptic.EnlargementCoverKernel
import Langlands.Stabilization.TwistedElliptic.EnlargementToralLift
import Langlands.Stabilization.TwistedElliptic.EnlargementCoverPoints
import Langlands.Stabilization.TwistedElliptic.EnlargementCentreProof
import Langlands.Stabilization.TwistedElliptic.EnlargementContinuity
import Langlands.Stabilization.TwistedElliptic.EnlargementAdelicFactors

/-! # Existence and independence of the class of a transporter -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- Each transporter admits a factorization. All factorizations represent the same
unique class, and every solution of the defect equations gives a continuous cocycle. -/
theorem transporterClassStatement : TransporterClassStatement.{u} :=
  TransporterConcrete.transporterClassStatement_of_statements
    enlargementCoverKernel enlargementToralLift enlargementStablePreimage enlargementCentre
    coverGaloisContinuity geometricCoverFactorization enlargementAdelicFactorization

end Langlands.Stabilization.TwistedElliptic
