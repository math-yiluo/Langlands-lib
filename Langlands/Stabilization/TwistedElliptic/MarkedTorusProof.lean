import Langlands.Stabilization.TwistedElliptic.MarkedTorusReduction
import Langlands.Stabilization.TwistedElliptic.EndoscopicTorusModelProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicTorusGeometricProof
import Langlands.Stabilization.TwistedElliptic.GeometricCharacterProof
import Langlands.Stabilization.TwistedElliptic.PreCharacterProof
import Langlands.Stabilization.TwistedElliptic.EndoscopicTransportProof
import Langlands.Stabilization.TwistedElliptic.MarkedIndexProof
import Langlands.Stabilization.TwistedElliptic.FixedTateTransportProof

/-! # Realizing a prescribed elliptic maximal torus -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- Every elliptic maximal torus of the endoscopic group occurs as a marking. -/
theorem markedTorus : MarkedTorusStatement.{u} := by
  intro F _ _ L A U i hi
  have ht : MarkedIndex.TorusData L := ⟨endoscopicTorusModel L, endoscopicTorusGeometric L⟩
  have htw : AdmissibleWeylTwistStatement.{u} :=
    regularWeylReduction (regularWeylOfLift (weylLiftOfFixed fixedWeyl))
  have hm := markedFrameOfData htw ht A i hi
  have hI := markedIndexOfFrame ht.2 endoscopicTransport A i hi hm
  exact occursOfMarkedIndex geometricCharacter preCharacter endoscopicTransport
    fixedTateTransport A i hi hI

end Langlands.Stabilization.TwistedElliptic
