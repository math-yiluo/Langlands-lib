import Langlands.Stabilization.TwistedElliptic.SpecialOrbitReductionProof
import Langlands.Stabilization.TwistedElliptic.TwistedOrbitInertiaProof
import Langlands.Stabilization.TwistedElliptic.CompactInertiaFinitenessProof

/-! # Stable refinement of a single geometric twisted orbit -/

namespace Langlands.Stabilization.TwistedElliptic
universe u

/-- A compact set of adelic witnesses picks out only finitely many stable
special classes within any given geometric twisted orbit. -/
theorem specialOrbitRefinement : SpecialOrbitRefinementStatement.{u} :=
  specialOrbitReduction twistedOrbitInertia compactInertiaFiniteness

end Langlands.Stabilization.TwistedElliptic
