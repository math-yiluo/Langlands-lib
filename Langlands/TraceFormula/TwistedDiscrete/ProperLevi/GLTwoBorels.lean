import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZero
import Langlands.Global.AdelicBlockEisensteinRoots
import Langlands.GroupScheme.Reductive.GeneralLinearWeyl
import Langlands.Representation.Shahidi.TwoBlocks
import Langlands.Endoscopy.Truncation.PinnedBlocksProof

/-! # The two Borels of the rational split group of degree two -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi

open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear Langlands.Global
  Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicBlockEisensteinGeometry

namespace GLTwo

local notation "R" => CommRingCat.of ℚ

/-- The ambient group over the rationals. -/
abbrev G := groupScheme (Fin 2) R

/-- Ordered singleton blocks. -/
abbrev blocks : Langlands.GeneralLinear.BlockShape 2 :=
  Langlands.Shahidi.twoBlocks 1 1 (by decide) (by decide)

/-- The common diagonal Levi. -/
abbrev M := blockLeviScheme (Fin 2) R (blockShapeWeight blocks)

instance affine : IsAffine G.X.left := isAffine_groupScheme (Fin 2) R
instance affineHom : IsAffineHom G.X.hom := isAffineHom_groupScheme (Fin 2) R
instance smooth : Smooth G.X.hom := smoothStatement (Fin 2) R
instance affineLevi : IsAffine M.X.left :=
  let : IsAffineHom M.X.hom :=
    (isClosedSubgroup_blockLeviHom (Fin 2) R (blockShapeWeight blocks)).isAffineHom
  isAffine_of_isAffineHom M.X.hom
instance finiteTypeLevi : LocallyOfFiniteType M.X.hom :=
  (isClosedSubgroup_blockLeviHom (Fin 2) R (blockShapeWeight blocks)).locallyOfFiniteType

/-- The permutation matrix exchanging the two coordinate lines. -/
def w : Over.mk (𝟙 (Spec R)) ⟶ G.X := permPoint R (Equiv.swap (0 : Fin 2) 1)

/-- The pinned inverse transpose with alternating signs. -/
abbrev θ : G ≅ G := Langlands.Endoscopy.Truncation.pinnedIso R 2

/-- An exchange of the two parabolics by the specified automorphism. -/
structure Exchange {D : InductionData ℚ G} (X Y : InducingParabolic D M) (τ : G ≅ G) where
  parabolic : X.P ≅ Y.P
  radical : X.U ≅ Y.U
  levi : M ≅ M
  embedding : X.p ≫ τ.hom = parabolic.hom ≫ Y.p
  onRadical : X.iU ≫ parabolic.hom = radical.hom ≫ Y.iU
  onLevi : X.l ≫ parabolic.hom = levi.hom ≫ Y.l
  projection : X.π ≫ levi.hom = parabolic.hom ≫ Y.π
  charts : MeasurePreserving (fun x => Y.e.symm (realWeylParameter X.l levi.inv Y.π (X.e x)))
    volume volume

end GLTwo

/-- The upper and lower Borels for the same diagonal Levi, with both the ordinary
and the pinned exchanges. -/
structure GLTwoBorels where
  D : InductionData ℚ GLTwo.G
  compact : D.K = standardCompactPoints ℚ 2
  X : InducingParabolic D GLTwo.M
  Y : InducingParabolic D GLTwo.M
  upper : X.P ≅ blockParabolicScheme (Fin 2) (CommRingCat.of ℚ) (blockShapeWeight GLTwo.blocks)
  upperMap : X.p = upper.hom ≫ blockParabolicHom (Fin 2) (CommRingCat.of ℚ)
    (blockShapeWeight GLTwo.blocks)
  diagonal : X.l ≫ X.p = blockLeviHom (Fin 2) (CommRingCat.of ℚ) (blockShapeWeight GLTwo.blocks)
  compatible : Y.Compatible X
  ordinary : GLTwo.Exchange X Y (GLTwo.G.innerIso GLTwo.w)
  pinned : GLTwo.Exchange X Y (GLTwo.θ ≪≫ GLTwo.G.innerIso GLTwo.w)

/-- Simultaneous existence of the two measured presentations for both exchanges. -/
def GLTwoBorelsStatement : Prop := Nonempty GLTwoBorels

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi
