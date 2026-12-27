import Langlands.Stabilization.TwistedElliptic.AdelicCosetEnlargement
import Langlands.Stabilization.TwistedElliptic.TorusResolutionSteps

/-! # Reduction of the adelic enlargement to reductivity of the neutral centralizer -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- The connected central enlargement exists if the neutral stable centralizer is reductive. -/
def AdelicEnlargementReductionStatement : Prop :=
  StableIdentityReductiveStatement.{u} → AdelicEnlargementStatement.{u}

end Langlands.Stabilization.TwistedElliptic
