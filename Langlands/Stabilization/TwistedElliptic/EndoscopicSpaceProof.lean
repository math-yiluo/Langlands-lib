import Langlands.Stabilization.TwistedElliptic.EndoscopicSpaceReduction
import Langlands.Stabilization.TwistedElliptic.TorusRealizationProof
import Langlands.Stabilization.TwistedElliptic.CentralRootKernel
import Langlands.Stabilization.TwistedElliptic.CommonTorusComparisonProof

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- Realization of the endoscopic group and comparison on conorms of central points
as in Labesse, §IV.3. -/
theorem endoscopicSpace : EndoscopicSpaceStatement.{u} :=
  endoscopicSpaceReduction torusRealization centralRootKernel commonTorusComparison

end Langlands.Stabilization.TwistedElliptic
