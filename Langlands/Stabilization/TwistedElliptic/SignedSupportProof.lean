import Langlands.Stabilization.TwistedElliptic.PinnedReturnProof

/-! # Signed support of the connected twisted centralizer -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- The connected centralizer roots are the restrictions of precisely the active orbits. -/
theorem signedSupport : SignedSupportStatement.{u} :=
  signedSupport_of_return pinnedReturn

end Langlands.Stabilization.TwistedElliptic
