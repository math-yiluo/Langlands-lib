import Langlands.TraceFormula.CyclicRegularInductionAtNonsplitPlacesReductionProof
import Langlands.BaseChange.CyclicInductionFundamentalLemma
import Langlands.BaseChange.CyclicInductionSupercuspidalCuspFormMatchingProof
import Langlands.BaseChange.CyclicInductionSupercuspidalEllipticTest
import Langlands.BaseChange.CyclicInductionGenericUnitaryNonvanishingLiftReduction
import Langlands.BaseChange.CyclicInductionDiscreteSeriesLiftProof
import Langlands.BaseChange.CyclicInductionInducedLift
import Langlands.BaseChange.InducedKappaTwistedCharacterNonvanishing
import Langlands.Representation.Classification.LocalFieldUnitaryGenericExhaustionProof

namespace Langlands.TraceFormula

open Langlands.BaseChange

universe uF uE uV uW

/-- Weak cyclic induction of a cuspidal class with supercuspidal components at two
non-split places and distinct conjugates at the first place. -/
theorem cyclicRegularInductionAtNonsplitPlaces :
    CyclicRegularInductionAtNonsplitPlacesStatement.{uF, uE, uV, uW} :=
  cyclicRegularInductionAtNonsplitPlacesReduction.{uF, uE, uV, uW}
    cyclicInductionFundamentalLemma.{uF, uE}
    cyclicInductionSupercuspidalCuspFormMatching.{uF, uE, uE}
    (cyclicInductionGenericUnitaryNonvanishingLift_of_inputs.{uF, uE, uF, uE}
      cyclicInductionDiscreteSeriesLift.{uF, uE, uF, uE}
      cyclicInductionInducedLift.{uF, uE, uF, uE}
      inducedKappaTwistedCharacterNonvanishing.{uF, uF}
      Langlands.Classification.localFieldUnitaryGenericExhaustion.{uE, uE})
    cyclicInductionSupercuspidalEllipticTest.{uF, uE, uE}

end Langlands.TraceFormula
