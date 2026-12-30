import Langlands.Stabilization.TwistedElliptic.RationalSummability
import Langlands.Stabilization.TwistedElliptic.EllipticFinitenessProof

/-! # Regrouping the rational elliptic trace by stable classes -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- Compact incidence gives the summability needed to distribute the rational
terms over the kernel classes and sum first within each stable class. -/
theorem rationalBlocks : RationalBlocksStatement.{u} :=
  rationalBlocks_of_summability (rationalSummability_of_finiteness ellipticFiniteness)

end Langlands.Stabilization.TwistedElliptic
