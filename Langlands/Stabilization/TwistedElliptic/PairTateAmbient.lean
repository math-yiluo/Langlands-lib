import Langlands.Stabilization.TwistedElliptic.PairTateCoordinates
import Langlands.Stabilization.TwistedElliptic.MatrixPairing
import Langlands.Stabilization.TwistedElliptic.RelativeCentre

/-! # Ambient cocharacter presentation and the map from the quotient torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Elliptic Elliptic.AdelicLocalization TorusClass GeometricRoot

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

variable {F : Type} [Field F]

namespace TorusClass

variable {S U V : CommGroupScheme (Spec (CommRingCat.of F))}

theorem cocharacterMap_comp (f : S.toGrp ⟶ U.toGrp) (g : U.toGrp ⟶ V.toGrp) (x : Adelic.X S) :
    cocharacterMap (f ≫ g) x = cocharacterMap g (cocharacterMap f x) := by
  change x ≫ geomTorusMap (f ≫ g) = (x ≫ geomTorusMap f) ≫ geomTorusMap g
  rw [EndoscopicTorus.geomTorusMap_comp, Category.assoc]

theorem cocharacterMap_id (x : Adelic.X S) : cocharacterMap (𝟙 S.toGrp) x = x := by
  change x ≫ geomTorusMap (𝟙 S.toGrp) = x
  rw [EndoscopicTorus.geomTorusMap_id, Category.comp_id]

end TorusClass

variable {L : QuasiSplitChart F} {H : GroupScheme (Spec (CommRingCat.of F))}

namespace EndoscopicTorus

variable (T : EndoscopicTorus L)

local notation "K" => AlgebraicClosure F

/-- The chosen simply connected torus and the preimage torus give the same image. -/
theorem projection_eq_zero_iff (x : Adelic.X T.R.T) :
    T.choice.projection K x = 0 ↔ ∃ y, cocharacterMap T.R.r y = x := by
  rw [AlgebraicFundamentalGroup.Choice.projection, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  let B := CommGroupScheme.baseChange (algebraBaseMap F K)
  constructor
  · rintro ⟨ν, rfl⟩
    refine ⟨ν ≫ B.map T.scIsoC.inv, ?_⟩
    change (ν ≫ B.map T.scIsoC.inv) ≫ B.map (Additive.ofMul T.R.r) = ν ≫ B.map T.choice.scToTorus
    rw [Category.assoc, ← Functor.map_comp, T.scIsoC_inv_r]
  · rintro ⟨ν, rfl⟩
    refine ⟨ν ≫ B.map T.scIsoC.hom, ?_⟩
    change (ν ≫ B.map T.scIsoC.hom) ≫ B.map T.choice.scToTorus = ν ≫ B.map (Additive.ofMul T.R.r)
    rw [Category.assoc, ← Functor.map_comp, T.scIsoC_hom_scToTorus]

/-- The ambient presentation uses the actual torus of the resolution. -/
def ambientPresentation : LatticePresentation T.R.r (centreAction T.choice) where
  proj := {
    toLinearMap := T.choice.projection K
    isIntertwining' := fun _ => rfl }
  onto := (T.choice.corootImage K).mkQ_surjective
  exact_iff := T.projection_eq_zero_iff

/-- The geometric inclusion of the quotient realizes `1 - θ`. -/
theorem image_v (x : Adelic.X T.R.T) :
    cocharacterMap T.image (cocharacterMap T.R.v x) = x - T.twistX x := by
  have h : geomTorusMap (T.R.v ≫ T.image) = 𝟙 _ - geomTorusMap T.twistT.hom := by
    apply Grp.hom_ext
    have ht := T.difference_geom (𝟙 _)
    rw [Category.id_comp, Category.id_comp] at ht
    exact ht
  rw [← cocharacterMap_comp]
  change x ≫ geomTorusMap (T.R.v ≫ T.image) = _
  rw [h, Preadditive.comp_sub, Category.comp_id, T.twistX_apply]

/-- The negative of the inclusion followed by the fundamental group projection. -/
def imageProjection : Representation.IntertwiningMap (geometricAction F T.R.V) (centreAction T.choice) :=
  -(T.ambientPresentation.proj.comp (cocharacterMap T.image))

theorem imageProjection_apply (x : Adelic.X T.R.V) :
    T.imageProjection x = -T.ambientPresentation.proj (cocharacterMap T.image x) := rfl

end EndoscopicTorus

namespace MatrixPairing

open Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic RelativeCentre

variable [NumberField F] {T : EndoscopicTorus L} {W : Type u} [Group W] [TopologicalSpace W]
  {B : TwistedMatrixLGroup W} {b : W → ComplexGL B.n} {U : EndoscopicDatum B b}
  (P : MatrixPairing T H U)

/-- With this sign the square commutes with the pullback minus the identity. -/
theorem imageProjection_v (x : Adelic.X T.R.T) :
    T.imageProjection (cocharacterMap T.R.v x) =
      (difference P.globalData (T.ambientPresentation.proj x)).val := by
  rw [T.imageProjection_apply, T.image_v, map_sub, neg_sub, difference_val]
  rfl

end MatrixPairing

end Langlands.Stabilization.TwistedElliptic
