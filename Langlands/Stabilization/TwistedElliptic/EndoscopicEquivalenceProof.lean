import Langlands.Stabilization.TwistedElliptic.EndoscopicEquivalenceReduction
import Langlands.Stabilization.TwistedElliptic.WeylComparisonProof
import Langlands.Stabilization.TwistedElliptic.MarkedTorusProof

/-! # Comparison of equivalent elliptic pairs and variation of the marking -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- Equivalent pairs give compatible isomorphisms, and every elliptic
maximal torus occurs as the marking of an equivalent pair. -/
theorem endoscopicEquivalence : EndoscopicEquivalenceStatement.{u} := by
  intro F _ _ L A
  exact endoscopicEquivalenceReduction weylComparison markedTorus A

end Langlands.Stabilization.TwistedElliptic
