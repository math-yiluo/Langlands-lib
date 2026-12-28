import Langlands.Stabilization.TwistedElliptic.AdelicCosetEndpointProof
import Langlands.Stabilization.TwistedElliptic.AdelicEnlargementProof
import Langlands.Stabilization.TwistedElliptic.AdelicCosetComparisonProof

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- Unique twisted endpoints and comparison with fixed geometric classes in every
connected central enlargement of a torus resolution. -/
theorem adelicCoset : AdelicCosetStatement.{u} := by
  intro F _ _ G hG θ p hq
  exact ⟨adelicCosetEndpoint hG θ p, fun R =>
    ⟨adelicEnlargement hG θ p hq R, adelicComparison R⟩⟩

end Langlands.Stabilization.TwistedElliptic
