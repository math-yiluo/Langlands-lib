import Langlands.Stabilization.TwistedElliptic.CorrectedUnitaryDetection

/-! # Realizing the detected unitary trial in a given system -/

open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.TwistedElliptic

open Global Corrected Corrected.Unitary
open Langlands.Stabilization.Descent.UnitaryOrbit (Chart)

/-- Every corrected indexing at the unitary identity admits a realization
with the prescribed frame and system, in any identity neighbourhood. -/
def CorrectedUnitaryRealizationStatement : Prop :=
  ∀ C : Chart, Nonempty (MW.Frame C.L) ∧
    (∃ Q, IsEndoscopicSystem C.D 1 Q) ∧
    ∀ (J : MW.Frame C.L) (Q : Set (EllipticEndoscopy C.L))
      (ha : EndoscopicAutomorphismStatement.{0}), Indexing C.hG C.D 1 J Q ha →
      ∀ V ∈ 𝓝 (1 : AdelicGroupPoints ℚ C.G),
        ∃ (s : Trial C) (e : Realization s), s.U ⊆ V ∧ s.Detected ∧ s.Signed ∧
          e.J = J ∧ e.Q = Q ∧ ¬ e.B.val.Relevant C.D e.ha e.z.val ∧
          ¬ (e.m e.B).Matches e.N s.f 0

end Langlands.Stabilization.TwistedElliptic
