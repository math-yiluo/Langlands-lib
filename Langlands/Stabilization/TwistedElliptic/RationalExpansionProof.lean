import Langlands.Stabilization.TwistedElliptic.RationalExpansionInputs
import Langlands.Stabilization.TwistedElliptic.ConnectedTamagawaProof
import Langlands.Stabilization.TwistedElliptic.SplitMeasureProof
import Langlands.Stabilization.TwistedElliptic.QuasiTamagawaProof
import Langlands.Stabilization.TwistedElliptic.OrbitMeasureProof
import Langlands.Stabilization.TwistedElliptic.OrbitalConvergenceProof
import Langlands.Stabilization.TwistedElliptic.EllipticFinitenessProof
import Langlands.Stabilization.TwistedElliptic.ConjugationInvariance

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- The rational elliptic sum in Labesse's Proposition V.1.2 is well defined. -/
theorem rationalExpansion : RationalExpansionStatement.{u} :=
  RationalExpansion.of_inputs {
    tamagawa := connectedTamagawa
    split := splitMeasureStatement
    quasi := quasiTamagawa
    orbit := orbitMeasure
    convergence := orbitalConvergence
    finiteness := ellipticFiniteness
    invariance := conjugationInvariance
  }

end Langlands.Stabilization.TwistedElliptic
