import Langlands.TraceFormula.CuspidalCyclicLiftSpectralComparisonRankReduction
import Langlands.TraceFormula.CuspidalCyclicLiftHigherDegree
import Langlands.BaseChange.TwistedCharacterLocalIntegrabilityProof
import Langlands.BaseChange.TwistedTraceRegularNonvanishing
import Langlands.Automorphic.Unramified.WeakBaseChangeFiberNormTraceReduction
import Langlands.Automorphic.Unramified.CyclicCuspidalFiberProof
import Langlands.TraceFormula.CyclicStableCuspidalDescentTraceIdentityReduction
import Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonProof
import Langlands.TraceFormula.CuspidalCyclicStableWeakLiftReduction
import Langlands.TraceFormula.CuspidalCyclicStableWeakLiftAtPlaceProof
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof

/-!
# The spectral comparison for a global cuspidal cyclic lift

This file proves `CuspidalCyclicLiftSpectralComparisonStatement` (Arthur–Clozel, Chapter 1,
§6.3) by assembling the rank, degree and higher-degree reductions with the Library proofs of
their premises.
-/

universe u uV uW

namespace Langlands.TraceFormula

/-- The spectral comparison for a global cuspidal cyclic lift, assuming the σ-stable weak lift.
The fibre-trace and descent-trace premises of the higher-degree reduction are supplied by the
Library proofs `cyclicCuspidalFiber` and `cyclicStableCuspidalSpectralComparison`. -/
theorem cuspidalCyclicLiftSpectralComparison_of_weakLift
    (hWeak : CuspidalCyclicStableWeakLiftStatement.{u, uV, uW}) :
    CuspidalCyclicLiftSpectralComparisonStatement.{u, uV, uW} :=
  have hFib :
      Langlands.Automorphic.Unramified.WeakBaseChangeFiberNormTraceStatement.{u, u, uV, uW} :=
    Langlands.Automorphic.Unramified.weakBaseChangeFiberNormTraceReduction.{u, u, uV, uW}
      Langlands.Automorphic.Unramified.cyclicCuspidalFiber.{u, u, uV, uV}
  have hDesc : CyclicStableCuspidalDescentTraceIdentityStatement.{u, u, uV, uW} :=
    cyclicStableCuspidalDescentTraceIdentity_of_reduction.{u, u, uV, uW}
      cyclicStableCuspidalSpectralComparison.{u, u, uV, uW} hFib
      Langlands.BaseChange.twistedTraceRegularNonvanishing.{u, u, u}
  cuspidalCyclicLiftSpectralComparisonRankReduction.{u, uV, uW}
    (cuspidalCyclicLiftSpectralComparisonDegreeReduction.{u, uV, uW}
      Langlands.BaseChange.twistedCharacterLocalIntegrability.{u, u, u}
      (cuspidalCyclicLiftSpectralComparisonHigherDegreeReduction.{u, uV, uW} hWeak hDesc hFib))

/-- The spectral comparison for a global cuspidal cyclic lift, assuming the σ-stable weak lift
at one prescribed finite place. The gluing reduction `cuspidalCyclicStableWeakLiftReduction`,
with Euler constituent recovery from `cuspidalSpectralRigidity`, turns it into the σ-stable
weak lift. -/
theorem cuspidalCyclicLiftSpectralComparison_of_weakLiftAtPlace
    (hAt : CuspidalCyclicStableWeakLiftAtPlaceStatement.{u, uV, uW}) :
    CuspidalCyclicLiftSpectralComparisonStatement.{u, uV, uW} :=
  cuspidalCyclicLiftSpectralComparison_of_weakLift
    (cuspidalCyclicStableWeakLiftReduction.{u, uV, uW}
      (Langlands.Automorphic.Unramified.cuspidalSpectralRigidity.{u, uW}).2.2 hAt)

/-- **Arthur–Clozel I.6.3.** The spectral comparison for a cuspidal representation of
`GL_{r+1}` over `K`, supercuspidal at two distinct split places, lifted along a cyclic
extension `L/K` of any degree. -/
theorem cuspidalCyclicLiftSpectralComparison :
    CuspidalCyclicLiftSpectralComparisonStatement.{u, uV, uW} :=
  cuspidalCyclicLiftSpectralComparison_of_weakLiftAtPlace
    cuspidalCyclicStableWeakLiftAtPlace.{u, uV, uW}

end Langlands.TraceFormula
