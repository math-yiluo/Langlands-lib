import Langlands.Stabilization.TwistedElliptic.MarkedCentralWeylProof
import Langlands.Stabilization.TwistedElliptic.SignedWeylProof

/-! # Comparing the two stable centralizer Weyl actions -/

namespace Langlands.Stabilization.TwistedElliptic.AdmissibleTriple

universe u

/-- For a twisted stabilizer carrying `w`, membership in the stable group is
 equivalent to membership of `w` in the centralizer Weyl group at the mark. -/
theorem centralWeylCriterion : CentralWeylCriterionStatement.{u} :=
  centralWeylCriterion_of_reflections markedCentralWeyl signedWeyl

end Langlands.Stabilization.TwistedElliptic.AdmissibleTriple
