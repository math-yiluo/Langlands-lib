import Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonOfSplitTestChoice
import Langlands.TraceFormula.CyclicScalarSplitPlaceTestChoice

/-!
# The stable cuspidal spectral comparison from three local twisted trace statements

`cyclicSplitPlaceRegularPairTestChoice_of_twistedTraces` derives
`CyclicSplitPlaceRegularPairTestChoiceStatement` from three local statements about twisted
traces:

* `SplitTensorTwistedTraceStatement` (twisted traces of tensor tests at a split cyclic place);
* `TwistedSupercuspidalEllipticNonvanishingStatement` (twisted traces of `σ`-stable
  supercuspidal representations are nonzero on some `σ`-elliptically supported test);
* `TwistedTraceRegularNonvanishingStatement` (twisted traces of irreducible admissible
  representations are nonzero on some `σ`-regularly supported test).

`CyclicStableCuspidalSpectralComparisonOfTwistedTracesStatement` asserts that
`CyclicStableCuspidalSpectralComparisonStatement` follows from the fundamental lemma, the
recovery of cuspidal Euler constituents, the cyclic cuspidal fibre statement and these three
local statements. See the paired Markdown.
-/

universe uF uE uV uW

namespace Langlands.TraceFormula

open Langlands.Automorphic.Unramified Langlands.BaseChange

/-- The three local twisted trace statements `SplitTensorTwistedTraceStatement`,
`TwistedSupercuspidalEllipticNonvanishingStatement` and
`TwistedTraceRegularNonvanishingStatement` (for local fields in the universe `uF`) imply
`CyclicSplitPlaceRegularPairTestChoiceStatement.{uF, uW}`. -/
theorem cyclicSplitPlaceRegularPairTestChoice_of_twistedTraces
    (hT : SplitTensorTwistedTraceStatement.{uF, uF})
    (hEll : TwistedSupercuspidalEllipticNonvanishingStatement.{uF, uF, uF})
    (hReg : TwistedTraceRegularNonvanishingStatement.{uF, uF, uF}) :
    CyclicSplitPlaceRegularPairTestChoiceStatement.{uF, uW} := by
  intro F E _ _ _ _ _ _ _ _ σ l hσ hl _ v w hw v₁ v₂ h12 h₁ h₂ r T P _ _ hstable hsc₁ hsc₂
  exact cyclicScalarSplitPlaceTestChoice.{uF, uW} F E r σ l v T P hT hEll hReg hσ hl hstable w hw
    v₁ v₂ h12 h₁ h₂ hsc₁ hsc₂

/-- **The stable cuspidal spectral comparison from three local twisted trace statements.** The
fundamental lemma, the recovery of cuspidal Euler constituents, the cyclic cuspidal fibre
statement, `SplitTensorTwistedTraceStatement`,
`TwistedSupercuspidalEllipticNonvanishingStatement` and
`TwistedTraceRegularNonvanishingStatement` (all for fields in the universe `uF`) imply
`CyclicStableCuspidalSpectralComparisonStatement` at all universes `uF, uE, uV, uW`. -/
def CyclicStableCuspidalSpectralComparisonOfTwistedTracesStatement : Prop :=
  FundamentalLemmaStatement.{uF, uF} →
  CuspidalEulerConstituentRecoveryStatement.{uF, uF} →
  CyclicCuspidalFiberStatement.{uF, uF, uV, uV} →
  SplitTensorTwistedTraceStatement.{uF, uF} →
  TwistedSupercuspidalEllipticNonvanishingStatement.{uF, uF, uF} →
  TwistedTraceRegularNonvanishingStatement.{uF, uF, uF} →
  CyclicStableCuspidalSpectralComparisonStatement.{uF, uE, uV, uW}

/-- Proof of `CyclicStableCuspidalSpectralComparisonOfTwistedTracesStatement`. -/
theorem cyclicStableCuspidalSpectralComparison_of_twistedTraces :
    CyclicStableCuspidalSpectralComparisonOfTwistedTracesStatement.{uF, uE, uV, uW} :=
  fun hFL hRec hFiber hT hEll hReg =>
    cyclicStableCuspidalSpectralComparison_of_splitTestChoice.{uF, uE, uV, uW} hFL hRec hFiber
      (cyclicSplitPlaceRegularPairTestChoice_of_twistedTraces.{uF, uW} hT hEll hReg)

end Langlands.TraceFormula
