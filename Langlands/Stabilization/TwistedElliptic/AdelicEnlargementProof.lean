import Langlands.Stabilization.TwistedElliptic.AdelicEnlargementReductionProof

/-! # Connected enlargement from a torus resolution -/

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Centralizer

universe u

/-- The required reductivity is part of the derived cover in the resolution. -/
theorem adelicEnlargement : AdelicEnlargementStatement.{u} := by
  intro F _ _ G hG θ p _ R
  refine AdelicPair.nonempty_of_generation hG θ R.closed R R.coverI.isConnectedReductive
    (center_inf_stable hG θ p).symm ?_
  intro K c hc hI hZ
  exact range_stableι_le hG θ p c hc hZ ((range_identityComponent_full_le hG θ p).trans hI)

end Langlands.Stabilization.TwistedElliptic
