import Langlands.TraceFormula.DivisionAlgebraCanonicalTraceExpansionStatement
import Langlands.TraceFormula.DivisionAlgebraCompactQuotient
import Langlands.TraceFormula.CanonicalCompactTraceExpansion

/-! # Trace class and the ordinary geometric expansion for division-algebra units -/

noncomputable section

namespace Langlands.TraceFormula

open Langlands.GroupScheme

set_option maxHeartbeats 2000000 in
/-- On the compact canonical quotient of a central division algebra, the trace of the
operator of any smooth compactly supported adelic test has the ordinary finite geometric
expansion. -/
theorem divisionAlgebraCanonicalTraceExpansion : DivisionAlgebraCanonicalTraceExpansionStatement := by
  intro F A _ _ _ _ _ _ hD f hf hfI
  exact canonicalCompactTraceExpansion
    F (FiniteAlgebraUnits.groupScheme (Module.finBasis F A)) hD
    (compactSpace_divisionAlgebraNormOneRationalQuotient F A hD) f hf hfI

end Langlands.TraceFormula
