import Langlands.Stabilization.TwistedElliptic.TamagawaMomentReduction
import Langlands.Representation.Hecke.ReductiveCornerFiniteTypeProof
import Langlands.Representation.Hecke.SphericalCharacterBoundProof

/-! # Laurent moments at infinitely many finite places -/

universe u

namespace Langlands.Stabilization.TwistedElliptic

/-- At infinitely many finite places the spherical corner admits a positive
element with the prescribed Laurent moments. -/
theorem auxiliarySphericalMoments : AuxiliarySphericalMomentsStatement.{u} :=
  auxiliarySphericalMoments_of_character_theory Hecke.reductiveCornerFiniteType
    Hecke.splitSphericalCharacterUnbounded

end Langlands.Stabilization.TwistedElliptic
