import Langlands.Global.NumberFieldAlmostAllLocalPoints
import Langlands.Global.GeometricAdeleLifting
import Langlands.GroupScheme.Reductive.AlmostAllPlacesTorsorPoints

/-! # Adelic points on smooth geometrically connected schemes -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Langlands.Global.FixedModelLocalProduct

namespace Langlands.Stabilization.TwistedElliptic

open Global GroupScheme Langlands.AlgebraicGeometry.PointTopology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

namespace AdelicSection

variable (F : Type u) [Field F] [NumberField F]
  (S : Finset (FinitePlace F))
  (M : Over (Spec (CommRingCat.of ((S : Set (FinitePlace F)).integer F))))
  (X : Over (Spec (CommRingCat.of F)))

/-- Assemble one point of the generic fibre from integral model points away
from a finite level and completion points at that level and at infinity. -/
def ofFactors [QuasiCompact M.hom] (e : numberFieldModelGenericFiber F S M ≅ X)
    (T : AdelicLevelIndexAbove S)
    (a : ∀ i, RingPoint ((S : Set (FinitePlace F)).integer F) M
      (NumberFieldLevelFactor F T.val i)) : NumberFieldAdelePoints F X := by
  let : CompactSpace M.left := QuasiCompact.compactSpace_of_compactSpace M.hom
  let p := (productPointMap_surjective ((S : Set (FinitePlace F)).integer F)
    (NumberFieldLevelFactor F T.val) M a).choose
  exact GeometricLocalTensor.fromLevel F S M X e T
    ((ringPointChangeRingEquiv ((S : Set (FinitePlace F)).integer F) M
      (FixedModelLocalProduct.numberFieldFactorAlgEquiv F S T)).symm p)

end AdelicSection

end Langlands.Stabilization.TwistedElliptic
