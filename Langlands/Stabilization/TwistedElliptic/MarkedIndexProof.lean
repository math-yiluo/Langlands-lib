import Langlands.Stabilization.TwistedElliptic.FixedWeylProof
import Langlands.Stabilization.TwistedElliptic.WeylLiftOfFixed
import Langlands.Stabilization.TwistedElliptic.RegularWeylOfLift
import Langlands.Stabilization.TwistedElliptic.RegularWeylReduction
import Langlands.Stabilization.TwistedElliptic.MarkedFrameOfTwist
import Langlands.Stabilization.TwistedElliptic.MarkedFrameReduction

/-! # Transfer of the marking and the geometric character to an admissible index -/

namespace Langlands.Stabilization.TwistedElliptic

universe u

/-- The fixed subgroup realizes the Weyl discrepancies needed to transfer the marking. -/
theorem markedIndex : MarkedIndexStatement.{u} :=
  markedFrameReduction (markedFrameOfTwist
    (regularWeylReduction (regularWeylOfLift (weylLiftOfFixed fixedWeyl))))

end Langlands.Stabilization.TwistedElliptic
