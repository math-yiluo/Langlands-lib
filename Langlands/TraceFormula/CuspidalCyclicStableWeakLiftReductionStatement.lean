import Langlands.TraceFormula.CuspidalCyclicStableWeakLiftStatement
import Langlands.TraceFormula.CuspidalCyclicStableWeakLiftAtPlaceStatement
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityStatement

/-!
# Reduction of the σ-stable weak lift to one place at a time

Statement only (no proof). The σ-stable weak lift with two split supercuspidal places,
`CuspidalCyclicStableWeakLiftStatement`, follows from Euler constituent recovery for cuspidal
representations over number fields, `CuspidalEulerConstituentRecoveryStatement` (Jacquet–Shalika
1981, Theorem 4.4, in Euler-polynomial form), and the same lift with the local properties at one
prescribed finite place, `CuspidalCyclicStableWeakLiftAtPlaceStatement`. See the paired Markdown.
-/

namespace Langlands.TraceFormula

universe u uV uW

/-- Euler constituent recovery `CuspidalEulerConstituentRecoveryStatement.{u, uW}` and the
σ-stable weak lift at one place `CuspidalCyclicStableWeakLiftAtPlaceStatement.{u, uV, uW}`
imply the σ-stable weak lift with two split supercuspidal places,
`CuspidalCyclicStableWeakLiftStatement.{u, uV, uW}`. -/
def CuspidalCyclicStableWeakLiftReductionStatement : Prop :=
  Langlands.Automorphic.Unramified.CuspidalEulerConstituentRecoveryStatement.{u, uW} →
    CuspidalCyclicStableWeakLiftAtPlaceStatement.{u, uV, uW} →
      CuspidalCyclicStableWeakLiftStatement.{u, uV, uW}

end Langlands.TraceFormula
