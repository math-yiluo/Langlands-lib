import Langlands.Stabilization.TwistedElliptic.WideCentralProductReduction
import Langlands.Stabilization.TwistedElliptic.WideCoverTorusProof

/-! # Geometric adelic factorization for a central product -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- Factor a point of the connected subgroup using the given cover and torus. -/
theorem wideCentralProductCoverTorus : WideCentralProductCoverTorusStatement.{u} :=
  wideCentralProductCoverTorus_of_wideCoverTorus wideCoverTorus

end Langlands.Stabilization.TwistedElliptic
