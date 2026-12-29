import Langlands.Stabilization.TwistedElliptic.PreFactorReduction
import Langlands.Stabilization.TwistedElliptic.StableCorootImageProof

/-! # Factorization through the pre-endoscopic torus -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- The first factorization of Labesse II.4.4 for the aligned special torus. -/
theorem preFactor : PreFactorStatement.{u} :=
  preFactor_of_stableCorootImage stableCorootImage

end Langlands.Stabilization.TwistedElliptic
