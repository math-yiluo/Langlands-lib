import Langlands.GroupScheme.Torus.GaloisNormSection
import Langlands.GroupScheme.AffineWeilRestrictionMaps
import Langlands.GroupScheme.CentralIsogeny.FpqcReflection
import Langlands.Global.AdelicCoverTorusProductNhdsProof
import Langlands.Stabilization.TwistedElliptic.AdelicNormEdge

/-! # Open adelic norm maps from a common Weil restriction -/

noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped NumberField NumberField.AdeleRing CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open GroupScheme

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable (F E : Type u) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine T.X.left]
    [IsAffine (GaloisPointComparison.baseChanged F E T.toGrp).X.left]
    [LocallyOfFiniteType (GaloisPointComparison.baseChanged F E T.toGrp).X.hom]

local notation "T₁" => GaloisPointComparison.baseChanged F E T.toGrp
local notation "W₁" => AffineWeil.groupScheme F E T₁

theorem norm_geometry (ht : IsSplitTorus T₁) :
    Surjective (GaloisNorm.norm F E T).hom.hom.left ∧
      GeometricallyConnected (GaloisNorm.norm F E T).hom.hom.left := by
  let b := algebraBaseMap F E
  let f := GaloisNorm.norm F E T
  obtain ⟨hs,hc⟩ := GaloisNorm.baseChange_geometry F E T ht
  have : Surjective b := (fieldExtension_fpqc F E).1
  have hp := baseChange_map_isPullback b f
  have : MorphismProperty.DescendsAlong
      (@GeometricallyConnected : MorphismProperty Scheme.{u}) @Surjective :=
    GeometricallyConnected.descendsAlong_surjective
  exact ⟨MorphismProperty.of_isPullback_of_descendsAlong (P := @Surjective)
    (Q := @Surjective) hp inferInstance hs,
    MorphismProperty.of_isPullback_of_descendsAlong (P := @GeometricallyConnected)
    (Q := @Surjective) hp inferInstance hc⟩

variable [NumberField F] [LocallyOfFiniteType T.X.hom]
    {U : GroupScheme (Spec (CommRingCat.of E))} [IsAffine U.X.left] [LocallyOfFiniteType U.X.hom]

/-- The norm after applying an isomorphism over `E` inside the restriction. -/
def normFamily (c : U ≅ T₁) :
    Global.AdelicGroupPoints F (AffineWeil.groupScheme F E U) →* Points T 𝔸[F] :=
  (AffineWeil.groupScheme F E U).affinePointsTarget
    (AffineWeil.map F E c.hom ≫ GaloisNorm.norm F E T) (CommAlgCat.of F 𝔸[F])

private theorem continuous_open_comp
    {X Y Z : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine X.X.left] [LocallyOfFiniteType X.X.hom]
    [IsAffine Z.X.left] [LocallyOfFiniteType Z.X.hom]
    (e : X ≅ Y) (q : Y ⟶ Z) (hm : Smooth q.hom.hom.left)
    (hs : Surjective q.hom.hom.left) (hc : GeometricallyConnected q.hom.hom.left) :
    Continuous (X.affinePointsTarget (e.hom ≫ q) (CommAlgCat.of F 𝔸[F])) ∧
    IsOpenMap (X.affinePointsTarget (e.hom ≫ q) (CommAlgCat.of F 𝔸[F])) := by
  have : IsIso e.hom.hom.hom.left := (Over.forget _).map_isIso ((Grp.forget _).map e.hom)
  have : Smooth (e.hom ≫ q).hom.hom.left := by
    rw [Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  have : Surjective (e.hom ≫ q).hom.hom.left := by
    rw [Grp.comp_hom_hom, Over.comp_left]
    infer_instance
  have : GeometricallyConnected (e.hom ≫ q).hom.hom.left := by
    rw [Grp.comp_hom_hom, Over.comp_left]
    exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected
      e.hom.hom.hom.left _).mpr inferInstance
  exact ⟨continuous_affinePointsTarget X (CommAlgCat.of F 𝔸[F]) (e.hom ≫ q),
    Global.isOpenMap_adelic_postcomp (G := X) (H := Z) (e.hom ≫ q).hom.hom⟩

theorem normFamily_continuous_open (ht : IsSplitTorus T₁) (c : U ≅ T₁) :
    Continuous (normFamily F E T c) ∧ IsOpenMap (normFamily F E T c) := by
  let e : AffineWeil.groupScheme F E U ≅ W₁ :=
    ⟨AffineWeil.map F E c.hom, AffineWeil.map F E c.inv,
      by rw [← AffineWeil.map_comp, c.hom_inv_id, AffineWeil.map_id],
      by rw [← AffineWeil.map_comp, c.inv_hom_id, AffineWeil.map_id]⟩
  obtain ⟨hs,hc⟩ := norm_geometry F E T ht
  exact continuous_open_comp F e (GaloisNorm.norm F E T)
    (GaloisNormSmoothnessProof.galoisNormSmoothness F E T ht) hs hc

end Langlands.Stabilization.TwistedElliptic.Adelic
