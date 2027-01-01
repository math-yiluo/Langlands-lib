import Langlands.Stabilization.TwistedElliptic.TorusClassTwoDuality
import Langlands.Stabilization.TwistedElliptic.CentralTamagawaIndex

/-! # Character index as a degree-two kernel order -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme CentralSequence Adelic

universe u

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

/-- If restriction has finite index, that index is the order of the kernel on
second cohomology of geometric adelic classes. -/
def TorusClassTwoKernelStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (S T : CommGroupScheme (Spec (CommRingCat.of F)))
    (_ : IsTorus S.toGrp) (_ : IsTorus T.toGrp) (k : S.toGrp ⟶ T.toGrp),
    0 < characterIndex k → Nat.card (classTwoMap k).onH0.ker = characterIndex k

end Langlands.Stabilization.TwistedElliptic
