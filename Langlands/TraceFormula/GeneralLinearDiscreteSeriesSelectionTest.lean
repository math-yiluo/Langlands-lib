import Langlands.BaseChange.DeterminantSlicePseudoCoefficientExistence
import Langlands.TraceFormula.GeneralLinearDiscreteSeriesSelectionTestReduction

/-!
# The square-integrable local selection test for `GL_n`

The determinant-slice pseudo-coefficient existence theorem supplies the input to
`DiscreteSeriesSelection.generalLinearDiscreteSeriesSelectionTestReduction`. The test function
is the restriction of a normalized pseudo-coefficient to `|det| = 1`.
-/

set_option autoImplicit false

universe u uV uW

namespace Langlands.TraceFormula

/-- **Square-integrable local selection test** at a finite place of a number field. -/
theorem generalLinearDiscreteSeriesSelectionTest :
    GeneralLinearDiscreteSeriesSelectionTestStatement.{u, uV, uW} :=
  DiscreteSeriesSelection.generalLinearDiscreteSeriesSelectionTestReduction.{u, uV, uW}
    Langlands.BaseChange.determinantSlicePseudoCoefficientExistence.{u, max u uV uW}

end Langlands.TraceFormula
