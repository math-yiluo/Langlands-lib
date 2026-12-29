import Langlands.Stabilization.TwistedElliptic.SplitMeasureReduction
import Langlands.Stabilization.TwistedElliptic.SplitCentreProof
import Langlands.Stabilization.TwistedElliptic.StableSplitComponentProof
import Langlands.Stabilization.TwistedElliptic.EllipticCharacterProof

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- The split Haar measures of all elliptic stable centralizers induce a common
normalization on the positive twisted centre (Labesse, Proposition V.1.2). -/
theorem splitMeasureStatement : SplitMeasureStatement.{u} :=
  splitMeasureStatement_of_inputs splitCentreStatement stableSplitComponent ellipticCharacter

end Langlands.Stabilization.TwistedElliptic
