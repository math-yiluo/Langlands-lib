import Langlands.TraceFormula.CyclicBaseChangeEllipticTraceIdentityStatement
import Langlands.TraceFormula.CyclicBaseChangeEllipticTraceIdentityOfSplitCentreComparison
import Langlands.TraceFormula.CyclicBaseChangeSplitCentreComparisonProducer
import Langlands.TraceFormula.GeneralLinearBaseChangeGlobalMatchingProof
import Langlands.BaseChange.FundamentalLemma
import Langlands.BaseChange.TwistedTraceRegularNonvanishing
import Langlands.BaseChange.TwistedSupercuspidalEllipticNonvanishing
import Langlands.BaseChange.TwistedSupercuspidalCuspFormMatching
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof
import Langlands.Automorphic.Unramified.CyclicCuspidalFiberProof

/-!
# The elliptic twisted trace identity at a non-split place

This module proves `CyclicBaseChangeEllipticTraceIdentityStatement` at all of its universe
parameters. The proof applies the reduction
`cyclicBaseChangeEllipticTraceIdentity_of_splitCentreComparison` to the cyclic cuspidal fibre
theorem, the elliptic nonvanishing of twisted supercuspidal characters and the spherical
comparison producer, and supplies the six premises of the producer by their Library proofs.
-/

namespace Langlands.TraceFormula

universe uF uE uV uW

open Langlands.BaseChange Langlands.Automorphic.Unramified in
/-- The elliptic twisted trace identity at a place of `F` with a single place of `E` above it,
for a cuspidal weak base change with supercuspidal components at two such places. -/
theorem cyclicBaseChangeEllipticTraceIdentity :
    CyclicBaseChangeEllipticTraceIdentityStatement.{uF, uE, uV, uW} :=
  cyclicBaseChangeEllipticTraceIdentity_of_splitCentreComparison.{uF, uE, uV, uW, uF, uF}
    cyclicCuspidalFiber.{uF, uF, uV, uV}
    twistedSupercuspidalEllipticNonvanishing.{uF, uF, uF}
    (cyclicBaseChangeSplitCentreComparisonProducer.{uF, uV, uW}
      generalLinearBaseChangeGlobalMatching.{uF} fundamentalLemma.{uF, uF}
      cuspidalSpectralRigidity.{uF, uF}.2.2 cuspidalSpectralRigidity.{uF, uW}.2.2
      twistedSupercuspidalCuspFormMatching.{uF, uF, uF}
      twistedTraceRegularNonvanishing.{uF, uF, uF})

end Langlands.TraceFormula
