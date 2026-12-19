import Langlands.TraceFormula.TwistedDiscrete.SpecializationStatement

open MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.TwistedDiscrete

/-- The identity adelic automorphism acts trivially on the canonical quotient's `L²`. -/
theorem canonicalIdentityTwist : CanonicalIdentityTwistStatement := by
  intro F _ _ G _ _ hG hN hC hR hθν
  refine LinearIsometryEquiv.ext fun φ => ?_
  rw [canonicalTwistIsometry_apply]
  refine Lp.ext ((twistOperator_coeFn _ _ hC _ _ φ).trans
    (Filter.Eventually.of_forall fun q => ?_))
  induction q using Quotient.inductionOn with
  | _ x => rfl

end Langlands.TraceFormula.TwistedDiscrete
