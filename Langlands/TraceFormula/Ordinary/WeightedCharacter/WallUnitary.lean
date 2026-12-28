import Langlands.TraceFormula.Ordinary.WeightedCharacter.WallCompact
import Langlands.TraceFormula.Ordinary.WeightedCharacter.CommonUnitary
import Langlands.TraceFormula.Ordinary.WeightedCharacter.MaximalUnitary

/-! # Analytic unitary normalization for a rank-one gallery step -/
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

/-- For a wall with compatible Iwasawa decompositions, normalize either
orientation using the same transverse coordinate at every base point. -/
def WallUnitaryStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {a : T.toGrp ⟶ parameterScheme χ}
    (hG : IsConnectedReductive G) (_ha : IsSplitComponent a)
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
          (_D : LeviNormalization χ A),
        Nonempty (ContinuedPair χ hG K hK x.val x.property hxK y.val y.property hyK A) ∧
        Nonempty (ContinuedPair χ hG K hK y.val y.property hyK x.val x.property hxK A) ∧
        Nonempty (InvariantPositiveForm A.representation) ∧
        ∀ (B : InvariantPositiveForm A.representation)
          (p : ContinuedPair χ hG K hK x.val x.property hxK y.val y.property hyK A)
          (q : ContinuedPair χ hG K hK y.val y.property hyK x.val x.property hxK A),
        let L := parameterScheme χ
        let hp := parameterProjection_continuous χ
        let hL := parameterScheme_isConnectedReductive χ hG
        let R := unramifiedRegularFunctions (normCharacters χ)
        let inc := algebraMap R (rationalUnramifiedFunctionField L hp hL)
        let V := CompactInductionPicture (commonDecomposition χ x.val x.property) K A
        let V' := CompactInductionPicture (commonDecomposition χ y.val y.property) K A
        let i := toNormed (commonDecomposition χ x.val x.property) K hK A B
        let j := toNormed (commonDecomposition χ y.val y.property) K hK A B
        let J := fun z => j.toLinearMap.comp ((p.presentation.continuedOperator z).comp i.symm.toLinearMap)
        let J' := fun z => i.toLinearMap.comp ((q.presentation.continuedOperator z).comp j.symm.toLinearMap)
        ∃ (qs : List (RationalUnitaryBasisPole L)) (m d : R),
          let Q := rationalUnitaryPoleProduct L qs
          let weight := inc (Q ^ 2 * m) / inc d
          (∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ), ℓ v = 1 → weight =
            (continuedCompositeRationalScalar L hp hL p.presentation q.presentation
              p.nonempty_region q.nonempty_region v ℓ)⁻¹) ∧
          (∀ (w : V') (ℓ : V' →ₗ[ℂ] ℂ), ℓ w = 1 → weight =
            (continuedCompositeRationalScalar L hp hL q.presentation p.presentation
              q.nonempty_region p.nonempty_region w ℓ)⁻¹) ∧
          FixedNormalization.{u,_,_,0} (W.wall.l ≫ W.wall.q) J J' Q m d ∧
          TransverseNormalization (W.wall.l ≫ W.wall.q) J J' Q m d k v)

end Langlands.TraceFormula.Ordinary.WeightedCharacter
