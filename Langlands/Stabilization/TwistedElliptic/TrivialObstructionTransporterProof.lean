import Langlands.Stabilization.TwistedElliptic.CriterionQuasiSplitDefect
import Langlands.Stabilization.TwistedElliptic.CriterionArchimedeanTorus
import Langlands.Stabilization.TwistedElliptic.InnerImageCoversProof

universe u

namespace Langlands.Stabilization.TwistedElliptic

/-- Globalization in Labesse IV.2.2 for a transporter whose class lies in
the original ambient image. The stable group may be disconnected. -/
theorem trivialObstructionTransporter : TrivialObstructionTransporterStatement.{u} :=
  trivialObstructionTransporter_of_defect innerImageCovers
    (simplyConnectedDefect_of_realization
      (Adelic.realization_of_quasiSplitTorusChoice quasiSplitTorusChoice))

end Langlands.Stabilization.TwistedElliptic
