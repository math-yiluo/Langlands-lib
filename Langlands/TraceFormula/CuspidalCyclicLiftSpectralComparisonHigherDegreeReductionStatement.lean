import Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonDegreeReductionStatement
import Langlands.TraceFormula.CuspidalCyclicStableWeakLiftStatement
import Langlands.TraceFormula.CyclicStableCuspidalDescentTraceIdentityStatement
import Langlands.Automorphic.Unramified.WeakBaseChangeFiberNormTraceStatement

/-!
# The spectral comparison for the cuspidal cyclic lift in higher degree: reduction to the weak lift

Statement only (no proof). `CuspidalCyclicLiftSpectralComparisonHigherDegreeReductionStatement`
is the implication from three Library propositions to
`CuspidalCyclicLiftSpectralComparisonHigherDegreeStatement`, the spectral comparison for the
cuspidal cyclic lift in rank `r ≠ 0` and degree `l ≠ 1`:

- `CuspidalCyclicStableWeakLiftStatement`: a σ-stable cuspidal weak lift with the residue-degree
  Satake parameters, isomorphic components at the split places and supercuspidal components above
  the two auxiliary places;
- `CyclicStableCuspidalDescentTraceIdentityStatement`: weak descent of a σ-stable cusp with a
  twisted trace identity at a place with one place above;
- `Langlands.Automorphic.Unramified.WeakBaseChangeFiberNormTraceStatement`: two cuspidal
  realizations with the same weak base change have equal local traces on tests supported on
  determinants in the norm group.

The field universes of the last two are both `u`. Assuming the three propositions, the
higher-degree comparison follows. The splitting is internal to this Library. See the paired
Markdown.
-/

universe u uV uW

namespace Langlands.TraceFormula

/-- **Reduction of the higher-degree spectral comparison to the weak lift.** The σ-stable weak
lift, the descent trace identity and the equality of local traces on a weak base-change fibre
(with both field universes `u`) imply `CuspidalCyclicLiftSpectralComparisonHigherDegreeStatement`.
-/
def CuspidalCyclicLiftSpectralComparisonHigherDegreeReductionStatement : Prop :=
  CuspidalCyclicStableWeakLiftStatement.{u, uV, uW} →
    CyclicStableCuspidalDescentTraceIdentityStatement.{u, u, uV, uW} →
      Langlands.Automorphic.Unramified.WeakBaseChangeFiberNormTraceStatement.{u, u, uV, uW} →
        CuspidalCyclicLiftSpectralComparisonHigherDegreeStatement.{u, uV, uW}

end Langlands.TraceFormula
