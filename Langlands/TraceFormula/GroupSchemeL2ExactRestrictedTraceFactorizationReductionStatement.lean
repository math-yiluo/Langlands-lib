import Langlands.TraceFormula.GroupSchemeL2ExactRestrictedTraceFactorizationStatement
import Langlands.Representation.Unitary.FinitePlaceFactorOccurrenceStatement
import Langlands.Representation.Unitary.InfiniteFactorOccurrenceStatement
import Langlands.Representation.Hecke.IntegralFamilyCornerCommutativityStatement

/-!
# Restricted tensor product trace factorization with the exact Haar constant from its three local inputs

The proposition `GroupSchemeL2ExactRestrictedTraceFactorizationReductionStatement` asserts that
`GroupSchemeL2ExactRestrictedTraceFactorizationStatement` follows from the three local results
from which `GroupSchemeL2RestrictedTraceFactorizationReductionStatement` derives
`GroupSchemeL2RestrictedTraceFactorizationStatement`:

* `FinitePlaceFactorOccurrenceStatement`: an irreducible unitary representation of a group `A`
  containing a homomorphic image of `G(F_v)`, `v` finite, with the splitting and continuity
  conditions of that statement, contains a nonzero equivariant image of an irreducible
  admissible representation of `G(F_v)`;
* `InfiniteFactorOccurrenceStatement`: under the same conditions for `G(F_∞)`, the space of the
  representation contains a nonzero closed `G(F_∞)`-invariant subspace irreducible under
  `G(F_∞)`;
* `Hecke.IntegralFamilyCornerCommutativityStatement`: the Hecke corners of an integral family of
  compact open subgroups are commutative at almost all places.

The exact statement has the hypotheses of `GroupSchemeL2RestrictedTraceFactorizationStatement`
and strengthens its conclusion: `μp p (U p) = 1` outside the finite set `Ebad`, and the constant
of the trace formula is determined by a volume identity for `Measure.haar`. The universe levels
of the hypotheses are those of `GroupSchemeL2RestrictedTraceFactorizationReductionStatement`.
The module contains no proof.
-/

namespace Langlands.TraceFormula

/-- **Restricted tensor product trace factorization with the exact Haar constant from the type I
occurrence theorems and the almost-everywhere commutativity of the Hecke corners.** The three
local inputs, at the universe levels `0` used by
`GroupSchemeL2ExactRestrictedTraceFactorizationStatement`, imply that statement. -/
def GroupSchemeL2ExactRestrictedTraceFactorizationReductionStatement : Prop :=
  Langlands.FinitePlaceFactorOccurrenceStatement.{0, 0, 0} →
    Langlands.InfiniteFactorOccurrenceStatement.{0, 0, 0} →
      Langlands.Hecke.IntegralFamilyCornerCommutativityStatement.{0} →
        GroupSchemeL2ExactRestrictedTraceFactorizationStatement

end Langlands.TraceFormula
