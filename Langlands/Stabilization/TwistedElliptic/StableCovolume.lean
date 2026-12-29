import Langlands.Stabilization.TwistedElliptic.StableSplitComponentProof

/-! # Finite positive strip covolumes for stable centralizers -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- Every Haar measure on the adelic points of a stable centralizer
of a rational quasi-semisimple point has a covolume, with character torsion
included in the strip formula. -/
theorem stableCovolume : StableCovolumeStatement.{u} :=
  stableCovolumeReduction stableIdentityReductive stableSplitComponent

end Langlands.Stabilization.TwistedElliptic
