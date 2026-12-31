import Langlands.Stabilization.TwistedElliptic.FiniteTransporterRealizationProof
import Langlands.Stabilization.TwistedElliptic.RelativeClassApproximationProof
import Langlands.Stabilization.TwistedElliptic.SpecialCentreProof
import Langlands.Stabilization.TwistedElliptic.SpecialRational
import Langlands.Stabilization.TwistedElliptic.ThreeToriKernelProof
import Langlands.Stabilization.TwistedElliptic.TransporterClassProof
import Langlands.Stabilization.TwistedElliptic.TransporterDifferentialProof

namespace Langlands.Stabilization.TwistedElliptic
universe u

/-- The full adelic image has finite quotient separated by its annihilator,
and transporter classes vary modulo the ambient image with fixed infinite endpoints. -/
theorem specialObstructionStatement : SpecialObstructionStatement.{u} :=
  specialObstructionStatement_of_inputs threeToriKernelFiniteness specialCentre
    specialSpaceStatement transporterClassStatement transporterDifferential
    relativeClassApproximation finiteTransporterRealization

end Langlands.Stabilization.TwistedElliptic
