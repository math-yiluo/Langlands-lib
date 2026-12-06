import Langlands.BaseChange.TwistedSupercuspidalCuspFormMatching
import Langlands.TraceFormula.CyclicStableCuspidalDescentFibreAtNonsplitPlacesReduction

/-! # Cyclic stable descent with its fibre at two non-split supercuspidal places -/

namespace Langlands.TraceFormula

universe uF uE uV uW

/-- Local supercuspidal matching gives stable cuspidal descent at the two given non-split
places, with the fibre of weak descents given by the distinct norm-kernel twists. -/
theorem cyclicStableCuspidalDescentFibreAtNonsplitPlaces :
    CyclicStableCuspidalDescentFibreAtNonsplitPlacesStatement.{uF, uE, uV, uW} :=
  cyclicStableCuspidalDescentFibreAtNonsplitPlacesReduction.{uF, uE, uV, uW}
    Langlands.BaseChange.twistedSupercuspidalCuspFormMatching.{uF, uF, uF}

end Langlands.TraceFormula
