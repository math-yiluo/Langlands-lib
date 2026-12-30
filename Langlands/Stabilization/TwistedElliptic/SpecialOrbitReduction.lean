import Langlands.Stabilization.TwistedElliptic.SpecialOrbitRefinement
import Langlands.Stabilization.TwistedElliptic.TwistedOrbitInertia
import Langlands.Stabilization.TwistedElliptic.CompactInertiaFiniteness

/-! # Reduction of stable refinement to inertia on geometric orbits and number fields -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- Geometric control of transporter components and arithmetic finiteness of
open subgroups passing compact inertia tests imply stable finiteness in one
geometric orbit. -/
def SpecialOrbitReductionStatement : Prop :=
  TwistedOrbitInertiaStatement.{u} → CompactInertiaFinitenessStatement.{u} →
    SpecialOrbitRefinementStatement.{u}

end Langlands.Stabilization.TwistedElliptic
