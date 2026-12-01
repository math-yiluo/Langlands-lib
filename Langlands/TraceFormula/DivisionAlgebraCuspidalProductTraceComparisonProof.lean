import Langlands.TraceFormula.DivisionAlgebraCuspidalProductTraceComparisonReduction
import Langlands.TraceFormula.DivisionAlgebraCuspidalSimpleTraceComparisonProof
import Langlands.TraceFormula.DivisionAlgebraRestrictedTestRegularity

/-!
# The cuspidal trace comparison between `GL_n` and a division algebra for restricted tensor products

This module proves `DivisionAlgebraCuspidalProductTraceComparisonStatement`. It adapts the
trace identity of Deligne–Kazhdan–Vignéras (1984, §B.1.a) between `GL_n` and the unit group of
a central division algebra to two designated finite places at which the algebra has division
charts, the algebra being split at every other place. For `n > 1` these are exactly the
ramified places of the algebra; `n = 1`, where the algebra is the ground field, is allowed. The
statement is for restricted tensor products. At the two places the components are matching
functions: elliptic supported on the split side and regular supported on the division side. A
further local component has vanishing constant terms, the local form of the supercuspidality
condition of Deligne–Kazhdan–Vignéras (1984, §A.1.b). Instead of a fixed central character and
compatible measures, both sides use the quotients by the positive split centre with
`Measure.haar` on the adelic groups. The constant is an explicit scalar fixed by the Haar
volumes of corresponding product sets.
-/

namespace Langlands.TraceFormula

/-- The cuspidal trace comparison between `GL_n` and the unit group of a central division
algebra for restricted tensor products. -/
theorem divisionAlgebraCuspidalProductTraceComparison :
    DivisionAlgebraCuspidalProductTraceComparisonStatement :=
  divisionAlgebraCuspidalProductTraceComparison_of_prerequisites
    divisionAlgebraCuspidalSimpleTraceComparison divisionAlgebraRestrictedTestRegularity

end Langlands.TraceFormula
