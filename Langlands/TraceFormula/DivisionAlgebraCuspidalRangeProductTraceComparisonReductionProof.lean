import Langlands.TraceFormula.DivisionAlgebraCuspidalRangeProductTraceComparisonReduction
import Langlands.TraceFormula.DivisionAlgebraCuspidalRangeProductTraceComparisonReductionStatement

/-!
# Proof of the trace comparison for restricted products with a cuspidal factor, from its two inputs

`divisionAlgebraCuspidalRangeProductTraceComparisonReduction` proves
`DivisionAlgebraCuspidalRangeProductTraceComparisonReductionStatement`. The implication is
`divisionAlgebraCuspidalRangeProductTraceComparison_of_prerequisites`. See the paired Markdown.
-/

namespace Langlands.TraceFormula

/-- **The trace comparison for restricted products with a cuspidal factor from the simple
trace comparison for tensors and the regularity of restricted product tests.** -/
theorem divisionAlgebraCuspidalRangeProductTraceComparisonReduction :
    DivisionAlgebraCuspidalRangeProductTraceComparisonReductionStatement :=
  divisionAlgebraCuspidalRangeProductTraceComparison_of_prerequisites

end Langlands.TraceFormula
