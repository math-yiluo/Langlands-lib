import Langlands.TraceFormula.CyclicRegularInductionAtNonsplitPlacesReductionOfTraceIdentity
import Langlands.TraceFormula.CyclicRegularInductionAtNonsplitPlacesTraceIdentityProof

/-! # The reduction for cyclic induction at two non-split places -/

set_option autoImplicit false

namespace Langlands.TraceFormula

universe uF uE uV uW

/-- The trace identity and the matched elliptic tests imply the reduction for
cyclic induction at two non-split supercuspidal places. -/
theorem cyclicRegularInductionAtNonsplitPlacesReduction :
    CyclicRegularInductionAtNonsplitPlacesReductionStatement.{uF, uE, uV, uW} :=
  cyclicRegularInductionAtNonsplitPlacesReduction_of_traceIdentity
    cyclicRegularInductionAtNonsplitPlacesTraceIdentity.{uF, uE, uV, uW}

end Langlands.TraceFormula
