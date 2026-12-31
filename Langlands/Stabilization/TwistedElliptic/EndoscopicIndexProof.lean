import Langlands.Stabilization.TwistedElliptic.EndoscopicIndexReduction
import Langlands.Stabilization.TwistedElliptic.SpecialPairsProof
import Langlands.Stabilization.TwistedElliptic.SpecialIndexProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicRestrictionProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicTransportProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicWeylProof
import Langlands.Stabilization.TwistedElliptic.PreCharacterProof
import Langlands.Stabilization.TwistedElliptic.AmbientToriProof
import Langlands.Stabilization.TwistedElliptic.AdmissibleTripleMarkedTorus
import Langlands.Stabilization.TwistedElliptic.TripleWeylReduction
import Langlands.Stabilization.TwistedElliptic.TransportNaturalityProof
import Langlands.Stabilization.TwistedElliptic.CentralWeylCriterionProof

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- The component identifications of Labesse IV.3.5 and their transport in IV.3.6. -/
theorem endoscopicIndex : EndoscopicIndexStatement.{u} :=
  endoscopicIndex_of_inputs specialPairs specialIndex endoscopicRestriction endoscopicTransport
    endoscopicWeyl preCharacter ambientTori AdmissibleTriple.markedTorus
    (AdmissibleTriple.weylComparison_of_central AdmissibleTriple.centralWeylCriterion)
    transportNaturality AdmissibleTriple.centralWeylCriterion

end Langlands.Stabilization.TwistedElliptic
