import Langlands.Stabilization.TwistedElliptic.CorrectedUnitaryNonvanishing

/-! # Geometric conorms of the unitary identity -/

open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Corrected Corrected.Unitary
open Langlands.Stabilization.Descent.UnitaryOrbit (Chart)

namespace Corrected.Unitary

/-- Toral conorms of geometric translates of the rational identity. -/
def identityMarks (C : Chart) (B : EllipticEndoscopy C.L) : Set B.I.T.Target :=
  {c | ∃ x, B.I.T.Represents (C.D.translate x (geometricPoint 1)) c}

/-- The part of the central form lying geometrically over the identity. -/
def OverIdentity (C : Chart) (B : EllipticEndoscopy C.L) (p : B.M.FPoints C.D) : Prop :=
  ∃ c ∈ identityMarks C B, ∃ x : Geom B.M.group, x⁻¹ * B.M.incl c * x = p.val

end Corrected.Unitary

/-- In each datum a finite set of marks detects precisely the linked lifts
from the identity stable class, and excludes the links from old triples. -/
def CorrectedUnitaryConormStatement : Prop :=
  ∀ (C : Chart) (B : EllipticEndoscopy C.L), (identityMarks C B).Finite ∧
    ∀ p : B.M.FPoints C.D,
      (∀ U : AdmissibleTriple C.D, U.A.Links B C.D U.point p → ¬ OverIdentity C B p) ∧
      ∀ v : Lift (hG := C.hG) C.D 1, v.Links B p →
        (OverIdentity C B p ↔ StablyConjugate C.hG C.θ 1 v.p.val)

end Langlands.Stabilization.TwistedElliptic
