import Langlands.TraceFormula.GroupSchemeL2RestrictedTraceFactorizationStatement
import Langlands.Representation.Unitary.FinitePlaceFactorOccurrenceStatement
import Langlands.Representation.Unitary.InfiniteFactorOccurrenceStatement
import Langlands.Representation.Hecke.IntegralFamilyCornerCommutativityStatement

/-!
# Restricted tensor product trace factorization from its three local inputs

The proposition `GroupSchemeL2RestrictedTraceFactorizationReductionStatement` asserts that
`GroupSchemeL2RestrictedTraceFactorizationStatement` follows from three local results:

* `FinitePlaceFactorOccurrenceStatement`: let `π` be an irreducible unitary representation of
  a group `A` and `incl : G(F_v) →* A`, `v` finite, a homomorphism such that every `a : A` is
  `incl y * c` for some `y` and some `c` commuting with every element of the image of `incl`,
  and such that the orbit maps `y ↦ π (incl y) x` are continuous; then some irreducible
  admissible representation of `G(F_v)` has a nonzero equivariant linear map into the space of
  `π` (type I property and admissibility at a finite place);
* `InfiniteFactorOccurrenceStatement`: under the same conditions on a homomorphism
  `incl : G(F_∞) →* A`, the space of `π` contains a nonzero closed `G(F_∞)`-invariant subspace
  that is irreducible under `G(F_∞)` (type I property at the archimedean places);
* `Hecke.IntegralFamilyCornerCommutativityStatement`: the Hecke corners of an integral family
  of compact open subgroups are commutative at almost all places.

The group `A = G(𝔸_F)`, with `incl` the inclusion of `G(F_v)` or of `G(F_∞)`, satisfies these
conditions: every point of `G(𝔸_F)` is the product of its component at `v` (or at `∞`) and a
point with component `1` there, which commutes with the image of `incl`.

The universe levels are those at which the target statement uses them: the number field, the
group of adelic points, the closed subspaces of the automorphic `L²` space and the
representation spaces all live in `Type`. The module contains no proof.
-/

namespace Langlands.TraceFormula

/-- **Restricted tensor product trace factorization from the type I occurrence theorems and
the almost-everywhere commutativity of the Hecke corners.** The three local inputs, at the
universe levels `0` used by `GroupSchemeL2RestrictedTraceFactorizationStatement`, imply that
statement. -/
def GroupSchemeL2RestrictedTraceFactorizationReductionStatement : Prop :=
  Langlands.FinitePlaceFactorOccurrenceStatement.{0, 0, 0} →
    Langlands.InfiniteFactorOccurrenceStatement.{0, 0, 0} →
      Langlands.Hecke.IntegralFamilyCornerCommutativityStatement.{0} →
        GroupSchemeL2RestrictedTraceFactorizationStatement

end Langlands.TraceFormula
