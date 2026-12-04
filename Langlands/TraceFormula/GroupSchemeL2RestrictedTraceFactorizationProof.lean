import Langlands.TraceFormula.GroupSchemeL2RestrictedTraceFactorizationReduction
import Langlands.Representation.Unitary.FinitePlaceFactorOccurrenceProof
import Langlands.Representation.Unitary.InfiniteFactorOccurrenceProof
import Langlands.Representation.Hecke.IntegralFamilyCornerCommutativityProof

/-!
# Restricted tensor product trace factorization on an irreducible canonical `L²` summand

This file applies `groupSchemeL2RestrictedTraceFactorizationReduction` to the finite-place
and archimedean occurrence theorems and to the commutativity of the Hecke corners of an
integral family, all at universe `0`.
-/

namespace Langlands.TraceFormula

/-- Restricted tensor product trace factorization on an irreducible canonical `L²` summand:
the ten clauses of `GroupSchemeL2RestrictedTraceFactorizationStatement`. -/
theorem groupSchemeL2RestrictedTraceFactorization :
    GroupSchemeL2RestrictedTraceFactorizationStatement :=
  groupSchemeL2RestrictedTraceFactorizationReduction
    Langlands.finitePlaceFactorOccurrence.{0, 0, 0}
    Langlands.infiniteFactorOccurrence.{0, 0, 0}
    Langlands.Hecke.integralFamilyCornerCommutativity.{0}

end Langlands.TraceFormula
