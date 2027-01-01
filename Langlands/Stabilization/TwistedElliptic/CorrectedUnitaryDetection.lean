import Langlands.Stabilization.TwistedElliptic.CorrectedUnitaryNonvanishing

/-! # Signed detection in arbitrarily small neighbourhoods of the unitary identity -/

open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.TwistedElliptic

open Global Corrected.Unitary
open Langlands.Stabilization.Descent.UnitaryOrbit (Chart)

/-- The two signed source integrals required of a realization, uniformly in
all normalized volumes and all choices of torus resolution. -/
def Corrected.Unitary.Trial.Signed {C : Chart} (s : Trial C) : Prop :=
  ∀ (N : StableMeasures C.hG C.θ) (R : Kappa.Resolution (one C)),
    Kappa.orbital (one C) R (N.dx (one C)) 1 s.f ≠ 0 ∧
    Kappa.orbital (one C) R (N.dx (one C)) 1 (fixedAverage s.M.dz s.f) ≠ 0

/-- The trial may be chosen after imposing any additional neighbourhood
condition. The stable measures exist independently of the test. -/
def CorrectedUnitaryDetectionStatement : Prop :=
  ∀ C : Chart, Nonempty (StableMeasures C.hG C.θ) ∧
    ∀ V ∈ 𝓝 (1 : AdelicGroupPoints ℚ C.G),
      ∃ s : Trial C, s.U ⊆ V ∧ s.Detected ∧ s.Signed

end Langlands.Stabilization.TwistedElliptic
