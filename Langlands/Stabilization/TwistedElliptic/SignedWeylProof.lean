import Langlands.Stabilization.TwistedElliptic.SignedSupportProof

/-! # Coroot lifts and Weyl actions of the twisted centralizer -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- The signed roots provide the coroot lifts and generate the stable action. -/
theorem signedWeyl : SignedWeylStatement.{u} :=
  signedWeyl_of_support signedSupport

end Langlands.Stabilization.TwistedElliptic
