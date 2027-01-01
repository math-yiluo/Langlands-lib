import Langlands.Stabilization.TwistedElliptic.TamagawaSphericalComparison
import Langlands.Representation.Hecke.SphericalCharacterBound

/-! # Reduction of auxiliary spherical moments to two local algebra properties -/

open Langlands.Hecke

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- The two local statements suffice to produce Laurent moments at infinitely
many finite places of each simply connected non-quasi-split number-field group. -/
def AuxiliarySphericalMomentsReductionStatement : Prop :=
  ReductiveCornerFiniteTypeStatement.{u} → SplitSphericalCharacterUnboundedStatement.{u} →
    AuxiliarySphericalMomentsStatement.{u}

end Langlands.Stabilization.TwistedElliptic
