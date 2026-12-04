import Langlands.TraceFormula.GroupSchemeL2ExactRestrictedTraceFactorizationReduction
import Langlands.Representation.Unitary.FinitePlaceFactorOccurrenceProof
import Langlands.Representation.Unitary.InfiniteFactorOccurrenceProof
import Langlands.Representation.Hecke.IntegralFamilyCornerCommutativityProof

/-!
# Restricted tensor product trace factorization with the exact Haar constant (proof)

The reduction `groupSchemeL2ExactRestrictedTraceFactorizationReduction` derives
`GroupSchemeL2ExactRestrictedTraceFactorizationStatement` from three local inputs: the
occurrence of the finite and archimedean factors (`Langlands.finitePlaceFactorOccurrence`,
`Langlands.infiniteFactorOccurrence`) and the commutativity of the Hecke corners of an
integral family at almost every finite place (`Langlands.Hecke.integralFamilyCornerCommutativity`).
This module applies it to these three theorems.
-/

namespace Langlands.TraceFormula

/-- **Restricted tensor product trace factorization on an irreducible summand of `L²([G])`,
with the exact constant.** The trace of the compression of `R(f)` to an irreducible summand is
`c · tr σ(f_∞) · ∏_{p ∈ S} Θ_{ρ p}(f_p)`, where `c > 0` is fixed by the Haar measures through
the adelic box-volume identity and `μp p (U p) = 1` outside `Ebad`. -/
theorem groupSchemeL2ExactRestrictedTraceFactorization :
    GroupSchemeL2ExactRestrictedTraceFactorizationStatement :=
  groupSchemeL2ExactRestrictedTraceFactorizationReduction
    Langlands.finitePlaceFactorOccurrence.{0, 0, 0}
    Langlands.infiniteFactorOccurrence.{0, 0, 0}
    Langlands.Hecke.integralFamilyCornerCommutativity.{0}

end Langlands.TraceFormula
