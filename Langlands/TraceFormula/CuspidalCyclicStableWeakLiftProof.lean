import Langlands.TraceFormula.CuspidalCyclicStableWeakLiftReduction
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof
import Langlands.TraceFormula.CuspidalCyclicStableWeakLiftAtPlaceProof

/-!
# The σ-stable weak lift with two split supercuspidal places (proof)

`cuspidalCyclicStableWeakLift` proves `CuspidalCyclicStableWeakLiftStatement` by the gluing
reduction `cuspidalCyclicStableWeakLiftReduction`, applied to Euler constituent recovery (the
third conjunct of `Langlands.Automorphic.Unramified.cuspidalSpectralRigidity`) and to the
σ-stable weak lift at one finite place.
-/

universe u uV uW

namespace Langlands.TraceFormula

/-- The σ-stable weak lift of a cuspidal representation of `GL_{r+1}` over `K` with two split
supercuspidal places to `L` (Arthur–Clozel 1989, Chapter 1, §6.3, adapted). -/
theorem cuspidalCyclicStableWeakLift : CuspidalCyclicStableWeakLiftStatement.{u, uV, uW} :=
  cuspidalCyclicStableWeakLiftReduction
    Langlands.Automorphic.Unramified.cuspidalSpectralRigidity.{u, uW}.2.2
    cuspidalCyclicStableWeakLiftAtPlace

end Langlands.TraceFormula
