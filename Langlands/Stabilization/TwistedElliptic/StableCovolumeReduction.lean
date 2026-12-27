import Langlands.Stabilization.TwistedElliptic.QuasiTamagawaInputs
import Langlands.Stabilization.TwistedElliptic.SplitMeasureInputs
import Langlands.Stabilization.TwistedElliptic.TorusResolutionSteps

/-! # Algebraic inputs for strip covolumes of stable centralizers -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- Reductivity of the neutral group and the character lattice properties
of the stable centralizer suffice for the existence of its covolume at
every Haar scale. -/
def StableCovolumeReductionStatement : Prop :=
  StableIdentityReductiveStatement.{u} → StableSplitComponentStatement.{u} →
    StableCovolumeStatement.{u}

end Langlands.Stabilization.TwistedElliptic
