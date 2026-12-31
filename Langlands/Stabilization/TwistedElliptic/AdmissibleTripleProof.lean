import Langlands.Stabilization.TwistedElliptic.AdmissibleTripleReduction
import Langlands.Stabilization.TwistedElliptic.SpecialPairsProof
import Langlands.Stabilization.TwistedElliptic.SpecialIndexProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicRestrictionProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicTransportProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylProof
import Langlands.Stabilization.TwistedElliptic.PreCharacterProof
import Langlands.Stabilization.TwistedElliptic.AmbientToriProof
import Langlands.Stabilization.TwistedElliptic.AdmissibleTripleMarkedTorus
import Langlands.Stabilization.TwistedElliptic.TripleWeylReduction
import Langlands.Stabilization.TwistedElliptic.CentralWeylCriterionProof
import Langlands.Stabilization.TwistedElliptic.TransportNaturalityProof

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- Pair equivalence lifts to elliptic admissible triples. A comparison of triples
preserves the marked conorm stably, and stable correspondence of conorms under
compatible endoscopic equivalence recovers pair equivalence. -/
theorem admissibleTriple : AdmissibleTripleStatement.{u} :=
  admissibleTriple_of_inputs specialPairs specialIndex endoscopicRestriction
    endoscopicTransport endoscopicWeyl preCharacter ambientTori AdmissibleTriple.markedTorus
    (AdmissibleTriple.weylComparison_of_central AdmissibleTriple.centralWeylCriterion)
    transportNaturality

end Langlands.Stabilization.TwistedElliptic
