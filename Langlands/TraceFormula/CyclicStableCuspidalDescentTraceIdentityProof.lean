import Langlands.TraceFormula.CyclicStableCuspidalDescentTraceIdentityReduction
import Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonProof
import Langlands.Automorphic.Unramified.WeakBaseChangeFiberNormTraceReduction
import Langlands.Automorphic.Unramified.CyclicCuspidalFiberProof
import Langlands.BaseChange.TwistedTraceRegularNonvanishing

/-!
# Weak descent of a stable cusp with a trace identity at a place with one place above

`cyclicStableCuspidalDescentTraceIdentity` proves
`CyclicStableCuspidalDescentTraceIdentityStatement` at all universes. It applies the reduction
`cyclicStableCuspidalDescentTraceIdentity_of_reduction` to three Library theorems:

* `cyclicStableCuspidalSpectralComparison`, the stable cuspidal spectral comparison at a
  place with one place above;
* `weakBaseChangeFiberNormTraceReduction cyclicCuspidalFiber`, equality of traces on
  norm-determinant test functions across a weak base change fibre, obtained from the cyclic
  cuspidal fibre theorem;
* `twistedTraceRegularNonvanishing`, nonvanishing of twisted traces on `σ`-regularly supported
  test functions.

See the paired Markdown.
-/

universe uF uE uV uW

namespace Langlands.TraceFormula

open Langlands.Automorphic.Unramified Langlands.BaseChange

/-- **Weak descent of a `σ`-stable unitary cusp, supercuspidal above two split places, with a
trace identity at a place with one place above** (Arthur–Clozel 1989, Chapter 1, §6.3(b);
Henniart–Lemaire 2011, II.6.16–II.6.17). -/
theorem cyclicStableCuspidalDescentTraceIdentity :
    CyclicStableCuspidalDescentTraceIdentityStatement.{uF, uE, uV, uW} :=
  cyclicStableCuspidalDescentTraceIdentity_of_reduction
    cyclicStableCuspidalSpectralComparison.{uF, uE, uV, uW}
    (weakBaseChangeFiberNormTraceReduction.{uF, uE, uV, uW} cyclicCuspidalFiber.{uF, uE, uV, uV})
    twistedTraceRegularNonvanishing.{uF, max uF uE, uE}

end Langlands.TraceFormula
