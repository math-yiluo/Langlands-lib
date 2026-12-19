import Langlands.TraceFormula.TwistedDiscrete.SpecializationStatement
import Langlands.Endoscopy.CentralPullbackAction

open Langlands.Endoscopy.RationalPullback.Central

namespace Langlands.TraceFormula.TwistedDiscrete

universe u

/-- The pullback at the identity is a unitary twist for the central-quotient action. -/
theorem centralPullbackTwist : CentralPullbackTwistStatement.{u} := by
  intro G _ _ _ Γ A D _ _ Q _ π S ν hω hπ hS hν R T hRT
  obtain ⟨_, h1, hmul, _, _, htwist⟩ :=
    (unitaryAction D S ν hω hπ hS hν).2 R T hRT
  have hfactor : ∀ (d : Γ) (a : G) v, T d a v = R a (T d 1 v) := by
    intro d a v
    simpa only [map_one, mul_one, Circle.coe_one, one_smul, h1] using htwist d 1 a 1 v
  refine ⟨h1, hmul, hfactor, ?_⟩
  intro d y v
  rw [representationOfUnitaryFamily_apply, representationOfUnitaryFamily_apply, ← hfactor]
  simpa only [one_mul, h1] using! htwist d 1 1 y v

end Langlands.TraceFormula.TwistedDiscrete
