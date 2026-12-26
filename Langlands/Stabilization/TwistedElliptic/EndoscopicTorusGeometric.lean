import Langlands.Stabilization.TwistedElliptic.EndoscopicPair

/-! # The geometric conditions on an endoscopic torus model

Labesse, *Stable twisted trace formula: elliptic terms*, §IV.1 (pp. 509–510) and §IV.3
(pp. 516–519). For an endoscopic torus model over any field, the inclusion of the torus
`T` in the quasi-split group, the twist on `T`, the quotient `T → V = T/T^θ*` of the torus
resolution and the coinvariant quotient `T → T_θ*` satisfy the conditions collected in
`EndoscopicTorus.Geometric`.
-/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- Every endoscopic torus model of a quasi-split chart over a field satisfies the
geometric conditions `EndoscopicTorus.Geometric`. -/
def EndoscopicTorusGeometricStatement : Prop :=
  ∀ {F : Type u} [Field F] (L : QuasiSplitChart F) (Y : EndoscopicTorus L), Y.Geometric

end Langlands.Stabilization.TwistedElliptic
