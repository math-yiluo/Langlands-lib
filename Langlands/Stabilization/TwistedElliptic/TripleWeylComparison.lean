import Langlands.Stabilization.TwistedElliptic.TripleWeylReduction
import Langlands.Stabilization.TwistedElliptic.CentralWeylCriterionProof

/-! # Weyl comparison for admissible triples -/

namespace Langlands.Stabilization.TwistedElliptic.AdmissibleTriple

universe u

/-- Pair transport matches roots and gives centralizer Weyl discrepancies.
Conversely, for an endoscopic equivalence carrying the special points by twisted
conjugation, these discrepancies imply the special cochain condition. -/
theorem weylComparison : WeylComparisonStatement.{u} :=
  weylComparison_of_central centralWeylCriterion

end Langlands.Stabilization.TwistedElliptic.AdmissibleTriple
