import Langlands.TraceFormula.Ordinary.WeightedCharacter.GalleryOperators

/-! # Dependence of normalized operators on the wall kernel -/
noncomputable section

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands Langlands.Plancherel

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

open Aubert.General Induction Aubert.General.RepresentedParabolic
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open DynamicCommonLeviComposition DynamicCommonLeviContinuation
open DynamicCommonLeviCompact DynamicCommonLeviStructuralComparison
open ActualCommonLeviTensor UnramifiedOperatorFamily StandardIntertwining
open DynamicCommonLeviPresentations

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel
  ActualCommonLeviV3.ambientMeasurable ActualCommonLeviV3.ambientBorel

open ActualCommonLeviV3

open ActualConjugateLeviCoherence (LeviNormalization)

open DynamicCommonLeviPairPoleClearing

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2

/-- Agreement on the valuation kernel of the wall Levi suffices to identify
any real normalization at two parameters, including singular ones. -/
def GalleryWallStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {a : T.toGrp ⟶ parameterScheme χ}
    (_ha : IsSplitComponent a) (M : GalleryModels.{u,uV} χ)
    {x y : GalleryVertex χ} (W : DynamicRankOneWall χ x.val y.val),
    letI : IsAffineHom W.wall.M.X.hom := W.wall.levi.isConnectedReductive.isAffineHom
    letI : IsAffine W.wall.M.X.left := isAffine_of_isAffineHom W.wall.M.X.hom
    letI : Smooth W.wall.M.X.hom := W.wall.levi.isConnectedReductive.smooth
    letI : TopologicalSpace (rationalPoints W.wall.M) := leviPointTopology W.wall.m W.wall.levi
    Wall.Cover M.K W →
    ∀ (p : M.Pair x y) (q : M.Pair y x) weight c N, M.Normalized p q weight c N →
    ∀ r s, (∀ k : Additive (rationalDiscreteValuationImage (parameterScheme χ)),
      rationalValuationImageMap (W.wall.l ≫ W.wall.q) k.toMul = 1 →
      galleryCoordinate (parameterScheme χ) (parameterScheme_isConnectedReductive χ M.hG) k r =
        galleryCoordinate (parameterScheme χ) (parameterScheme_isConnectedReductive χ M.hG) k s) →
      c r = c s ∧ N r = N s ∧ weight r = weight s

end Langlands.TraceFormula.Ordinary.WeightedCharacter
