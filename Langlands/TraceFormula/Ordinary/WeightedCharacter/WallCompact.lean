import Langlands.TraceFormula.Ordinary.WeightedCharacter.MaximalAxis
import Langlands.Representation.Plancherel.DynamicRankOneGalleryFactors
import Langlands.Representation.Plancherel.DynamicCommonLeviGalleryComposite

/-! # Dependence of a compact continued gallery operator on the wall coordinate -/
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

/-- Iwasawa decomposition in the intermediate Levi by a compact subgroup
mapping into the given compact subgroup of the ambient group. -/
def Wall.Cover {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    (K : OpenSubgroup (rationalPoints G)) {x y : GalleryVertex χ}
    (W : DynamicRankOneWall χ x.val y.val) : Prop :=
  letI : TopologicalSpace (rationalPoints W.wall.M) := leviPointTopology W.wall.m W.wall.levi
  ∃ D : Subgroup (rationalPoints W.wall.M), IsCompact (D : Set (rationalPoints W.wall.M)) ∧
    (∀ k : D, rationalPoints.map (W.wall.m ≫ W.wall.p) k.val ∈ K) ∧
    ∀ m : rationalPoints W.wall.M, ∃ p : pointImage W.wall.q, ∃ k : D, m = p.val * k.val

/-- On the common regular locus the actual compact continued map depends
only on the transverse coordinate, uniformly in the inducing data. -/
def WallCompactStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {a : T.toGrp ⟶ parameterScheme χ}
    (hG : IsConnectedReductive G) (ha : IsSplitComponent a)
    (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
    {x y : GalleryVertex χ} (W : DynamicRankOneWall χ x.val y.val),
    letI : IsAffineHom W.wall.M.X.hom := W.wall.levi.isConnectedReductive.isAffineHom
    letI : IsAffine W.wall.M.X.left := isAffine_of_isAffineHom W.wall.M.X.hom
    letI : Smooth W.wall.M.X.hom := W.wall.levi.isConnectedReductive.smooth
    letI : TopologicalSpace (rationalPoints W.wall.M) := leviPointTopology W.wall.m W.wall.levi
    ∃ k v, TransverseAxis (W.wall.l ≫ W.wall.q) k v ∧
      (Wall.Cover K W →
        ∀ (hxK : ∀ g : rationalPoints G, ∃ p : parabolic x.val, ∃ k : K, g = (p : rationalPoints G) * k)
          (hyK : ∀ g : rationalPoints G, ∃ p : parabolic y.val, ∃ k : K, g = (p : rationalPoints G) * k)
          (A : SmoothRep.{0, u, uV} ℂ (levi χ))
          (p : ContinuedPair χ hG K hK x.val x.property hxK y.val y.property hyK A)
          (z : unitaryUnramifiedCharacters (normCharacters χ)),
        let Z := fun w => unitaryToUnramified (parameterScheme χ) (unitaryTwist (parameterScheme χ) z w 1)
        let reg := fun w => representedIsPQRegular hG (galleryVertexData hG ha x)
          (galleryVertexData hG ha y) (SmoothRep.pullback (parameterHomeomorph χ) (twistObject χ (Z w) A))
        ∀ w w' (h : Z w ∈ p.regularRegion) (h' : Z w' ∈ p.regularRegion),
          reg w → reg w' → (w.val k).im = (w'.val k).im →
          p.presentation.continuedOperator ⟨Z w, h⟩ = p.presentation.continuedOperator ⟨Z w', h'⟩)

end Langlands.TraceFormula.Ordinary.WeightedCharacter
