import Langlands.TraceFormula.DivisionAlgebraCuspidalRangeProductTraceComparisonStatement
import Langlands.TraceFormula.DivisionAlgebraCuspidalSimpleTraceComparisonStatement
import Langlands.TraceFormula.DivisionAlgebraRestrictedTestRegularityStatement

/-!
# The trace comparison for restricted products with a cuspidal factor, from its two inputs

The proposition `DivisionAlgebraCuspidalRangeProductTraceComparisonReductionStatement`
asserts that `DivisionAlgebraCuspidalRangeProductTraceComparisonStatement` follows from two
results:

* `DivisionAlgebraCuspidalSimpleTraceComparisonStatement`: the equality of the traces on the
  full canonical quotients of `GL_n` and of the unit group of a central division algebra of
  dimension `n²` over a number field, for a finite sum of tensors on the split side with a
  local unipotent vanishing condition and regular elliptic support at a finite place, under
  matching of the orbital integrals at the rational points;
* `DivisionAlgebraRestrictedTestRegularityStatement`: let `U'` be a uniformly integral family
  of subgroups of the local points of the unit group of a finite-dimensional algebra, compact
  and open at every finite place, such that for every adelic point `x` of the unit group the
  component `x_p` belongs to `U' p` for all but finitely many finite places `p`. Then the
  restricted products of a smooth compactly supported archimedean kernel, of locally constant
  compactly supported functions at finitely many places and of the indicator functions of
  the `U' p` at the other finite places are adelic test functions.

The module contains no proof. See the paired Markdown.
-/

namespace Langlands.TraceFormula

/-- **The trace comparison for restricted products with a cuspidal factor from the simple
trace comparison for tensors and the regularity of restricted product tests.** The simple
trace comparison for sums of tensors with matching rational orbital terms and the regularity
of restricted product tests on the unit group imply the comparison of the traces of locally
matching restricted products with a cuspidal factor at the first division place and regular
support at the second. -/
def DivisionAlgebraCuspidalRangeProductTraceComparisonReductionStatement : Prop :=
  DivisionAlgebraCuspidalSimpleTraceComparisonStatement →
    DivisionAlgebraRestrictedTestRegularityStatement →
      DivisionAlgebraCuspidalRangeProductTraceComparisonStatement

end Langlands.TraceFormula
