import Langlands.Stabilization.TwistedElliptic.RationalGaugeLevels

/-! # Independence of gauge levels on a fixed group -/

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme TraceDensity

universe u

/-- Changing the rational gauge data and the rectangle on one group has
asymptotically trivial effect on the finite strip volumes. -/
def RationalGaugeIndependenceStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {A : GroupScheme (Spec (CommRingCat.of F))}
    {d : ℕ} (a b : GaugeLevel A d),
    Tendsto (fun s => a.volume s / b.volume s) atTop (𝓝 1)

end Langlands.Stabilization.TwistedElliptic
