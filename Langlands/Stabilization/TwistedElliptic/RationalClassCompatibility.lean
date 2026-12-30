import Langlands.Stabilization.TwistedElliptic.RationalCommutatorsProof
import Langlands.Stabilization.TwistedElliptic.RationalMatchingReduction
import Langlands.Stabilization.TwistedElliptic.RationalProduct
import Langlands.Stabilization.TwistedElliptic.RationalFactorReduction
import Langlands.Stabilization.TwistedElliptic.RationalClassReductionProof
import Langlands.Stabilization.TwistedElliptic.SpecialRational
import Langlands.Stabilization.TwistedElliptic.TransporterClassProof

/-! # Comparison of the rational coset and transporter classes -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- Every induced transport agrees with the change of base point on classes. -/
theorem rationalClassCompatibility : RationalClassCompatibilityStatement.{u} :=
  rationalClassReduction specialSpaceStatement transporterClassStatement
    (rationalFactorReduction
      (rationalProductReduction (rationalMatchingReduction rationalCommutators)))

end Langlands.Stabilization.TwistedElliptic
