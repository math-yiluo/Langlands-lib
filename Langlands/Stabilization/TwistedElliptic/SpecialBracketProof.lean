import Langlands.Stabilization.TwistedElliptic.SpecialBracketReductionProof
import Langlands.Stabilization.TwistedElliptic.InnerLawsProof
import Langlands.Stabilization.TwistedElliptic.InnerSmallNearOneProof
import Langlands.Stabilization.TwistedElliptic.InnerImageCoversProof
import Langlands.Stabilization.TwistedElliptic.TranslateLawsProof
import Langlands.Stabilization.TwistedElliptic.SpecialRational
import Langlands.Stabilization.TwistedElliptic.TransporterClassProof

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- The inner bracket, detection of trivial restriction, and right translation
on the special space. -/
theorem specialBracket : SpecialBracketStatement.{u} :=
  specialBracketReduction innerLaws innerSmallNearOne innerImageCovers
    translateLaws specialSpaceStatement transporterClassStatement

end Langlands.Stabilization.TwistedElliptic
