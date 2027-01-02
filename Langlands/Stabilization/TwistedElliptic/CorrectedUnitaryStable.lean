import Langlands.Stabilization.TwistedElliptic.CorrectedUnitaryNonvanishing

/-! # Stable conjugacy over the unitary identity -/

open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Corrected
open Langlands.Stabilization.Descent.UnitaryOrbit (Chart)

/-- At a point linked to the identity stable class the stable centralizer
is full and geometric conjugacy of rational points implies stable conjugacy. -/
def CorrectedUnitaryStableStatement : Prop :=
  ∀ (C : Chart) (v : Lift (hG := C.hG) C.D 1), StablyConjugate C.hG C.θ 1 v.p.val →
    ∀ (B : EllipticEndoscopy C.L) (p : B.M.FPoints C.D), v.Links B p →
      (∀ z : Geom B.M.group, z * p.val = p.val * z → z ∈ B.stableGroup p.val) ∧
      ∀ q : B.M.FPoints C.D, (∃ x : Geom B.M.group, x⁻¹ * p.val * x = q.val) →
        B.Stable p.val q.val

end Langlands.Stabilization.TwistedElliptic
