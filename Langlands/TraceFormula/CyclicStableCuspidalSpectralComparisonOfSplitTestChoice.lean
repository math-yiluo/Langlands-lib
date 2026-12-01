import Langlands.TraceFormula.CyclicStableCuspidalHeckeExpansionOnSplitCentreOfTestChoice
import Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonUniverse
import Langlands.TraceFormula.GeneralLinearBaseChangeGlobalMatchingProof

/-!
# The stable cuspidal spectral comparison from a choice of auxiliary tests

`CyclicStableCuspidalSpectralComparisonOfSplitTestChoiceStatement` asserts that
`CyclicStableCuspidalSpectralComparisonStatement` follows from four inputs:

* the fundamental lemma;
* the recovery of cuspidal Euler constituents;
* the cyclic cuspidal fibre statement;
* `CyclicSplitPlaceRegularPairTestChoiceStatement`.

The proof composes four reductions with the proof `generalLinearBaseChangeGlobalMatching` of the
global matching statement. See the paired Markdown.
-/

universe uF uE uV uW

namespace Langlands.TraceFormula

open Langlands.Automorphic.Unramified Langlands.BaseChange

/-- **The stable cuspidal spectral comparison from a choice of auxiliary tests.** The
fundamental lemma, the recovery of cuspidal Euler constituents, the cyclic cuspidal fibre
statement (all for fields in the universe `uF`) and
`CyclicSplitPlaceRegularPairTestChoiceStatement` imply
`CyclicStableCuspidalSpectralComparisonStatement` at all universes `uF, uE, uV, uW`. -/
def CyclicStableCuspidalSpectralComparisonOfSplitTestChoiceStatement : Prop :=
  FundamentalLemmaStatement.{uF, uF} →
  CuspidalEulerConstituentRecoveryStatement.{uF, uF} →
  CyclicCuspidalFiberStatement.{uF, uF, uV, uV} →
  CyclicSplitPlaceRegularPairTestChoiceStatement.{uF, uW} →
  CyclicStableCuspidalSpectralComparisonStatement.{uF, uE, uV, uW}

/-- Proof of `CyclicStableCuspidalSpectralComparisonOfSplitTestChoiceStatement`. -/
theorem cyclicStableCuspidalSpectralComparison_of_splitTestChoice :
    CyclicStableCuspidalSpectralComparisonOfSplitTestChoiceStatement.{uF, uE, uV, uW} :=
  fun hFL hRec hFiber hTC =>
    cyclicStableCuspidalSpectralComparison_of_sameUniverse.{uF, uE, uV, uW}
      (cyclicStableCuspidalSpectralComparison_of_splitCentre.{uF, uV, uW}
        (cyclicStableCuspidalSpectralComparisonOnSplitCentre_of_heckeExpansion.{uF, uV, uW}
          hFiber
          (cyclicStableCuspidalHeckeExpansionOnSplitCentre_of_testChoice.{uF, uV, uW}
            generalLinearBaseChangeGlobalMatching.{uF} hFL hRec hTC)))

end Langlands.TraceFormula
