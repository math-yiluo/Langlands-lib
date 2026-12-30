import Langlands.Stabilization.TwistedElliptic.PeriodicityReduction
import Langlands.Stabilization.TwistedElliptic.ClassEdgeIndex

/-! # Periodicity of the special κ-orbital integrals -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- Periodicity before and after averaging over the fixed positive centre. -/
theorem specialPeriodicity : SpecialPeriodicityStatement.{u} := by
  intro F _ _ G hG θ L D q M R P dx hq _ _ _ hdx f hf
  obtain ⟨h, h'⟩ := Enlargement.Volume.periodic_of_classEdge hG hq
    R.finiteIndex_classEdge hdx hf
  exact ⟨h, fun dz _ => h' dz⟩

end Langlands.Stabilization.TwistedElliptic
