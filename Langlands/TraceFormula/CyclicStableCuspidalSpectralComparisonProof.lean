import Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonOfSplitTestChoice
import Langlands.TraceFormula.CyclicScalarSplitPlaceTestChoice
import Langlands.BaseChange.FundamentalLemma
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof
import Langlands.Automorphic.Unramified.CyclicCuspidalFiberProof
import Langlands.BaseChange.SplitTensorTwistedTraceProof
import Langlands.BaseChange.TwistedSupercuspidalEllipticNonvanishing
import Langlands.BaseChange.TwistedTraceRegularNonvanishing

/-!
# The stable cuspidal spectral comparison at a place with one place above

`cyclicStableCuspidalSpectralComparison` proves `CyclicStableCuspidalSpectralComparisonStatement`
at all universes. It applies `cyclicStableCuspidalSpectralComparison_of_splitTestChoice` to the
fundamental lemma, the recovery of cuspidal Euler constituents, the cyclic cuspidal fibre
theorem and the choice of auxiliary tests at the split places. The test choice comes from
`cyclicScalarSplitPlaceTestChoice` with the three local twisted trace theorems. See the paired
Markdown.
-/

universe uF uE uV uW

namespace Langlands.TraceFormula

open Langlands.Automorphic.Unramified Langlands.BaseChange

/-- **The stable cuspidal spectral comparison at a place with one place above**
(Arthur–Clozel 1989, Chapter 1, §6.3(b), the local comparison obtained from the global
identity (6.5)). -/
theorem cyclicStableCuspidalSpectralComparison :
    CyclicStableCuspidalSpectralComparisonStatement.{uF, uE, uV, uW} := by
  have hTC : CyclicSplitPlaceRegularPairTestChoiceStatement.{uF, uW} := by
    intro F E _ _ _ _ _ _ _ _ σ l hσ hl _ v w hw v₁ v₂ h12 h₁ h₂ r T P _ _ hstable hsc₁ hsc₂
    exact cyclicScalarSplitPlaceTestChoice.{uF, uW} F E r σ l v T P
      splitTensorTwistedTrace.{uF, uF} twistedSupercuspidalEllipticNonvanishing.{uF, uF, uF}
      twistedTraceRegularNonvanishing.{uF, uF, uF} hσ hl hstable w hw v₁ v₂ h12 h₁ h₂ hsc₁ hsc₂
  exact cyclicStableCuspidalSpectralComparison_of_splitTestChoice.{uF, uE, uV, uW}
    fundamentalLemma.{uF, uF} (cuspidalSpectralRigidity.{uF, uF}).2.2
    cyclicCuspidalFiber.{uF, uF, uV, uV} hTC

end Langlands.TraceFormula
