import Langlands.BaseChange.CyclicInductionNonvanishingLiftUniverse
import Langlands.TraceFormula.CyclicInductionSplitCentreTraceComparison
import Langlands.TraceFormula.CyclicInductionTraceIdentityOfCommonFieldUniverse

/-! # The trace identity at the second non-split place -/

set_option autoImplicit false

namespace Langlands.TraceFormula

open Langlands.BaseChange

universe uF uE uV uW

/-- The simple trace comparison gives the cyclic induction identity at the second
non-split place, with independent universes for the fields and representations. -/
theorem cyclicRegularInductionAtNonsplitPlacesTraceIdentity :
    CyclicRegularInductionAtNonsplitPlacesTraceIdentityStatement.{uF, uE, uV, uW} := by
  intro hFL hCM hNV
  exact cyclicInductionTraceIdentity_of_commonFieldUniverse.{uF, uE, uV, uW}
    (cyclicRegularInductionTraceIdentity_of_splitCentre.{uF, uF, uV, uW}
      cyclicRegularInductionSplitCentreTraceIdentity_sameFieldUniverse.{uF, uV, uW})
    (cyclicInductionFundamentalLemma_of_upperUniverse.{uF, uE, uF} hFL)
    (cyclicInductionCuspFormMatching_of_upperUniverses.{uF, uE, uF, uE, uF} hCM)
    (cyclicInductionNonvanishingLift_of_upperUniverses.{uF, uE, uF, uF, uE, uF} hNV)
    hFL hCM hNV

end Langlands.TraceFormula
