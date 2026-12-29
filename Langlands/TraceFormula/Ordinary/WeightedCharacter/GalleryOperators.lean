import Langlands.TraceFormula.Ordinary.WeightedCharacter.WallCover
import Langlands.TraceFormula.Ordinary.WeightedCharacter.GalleryParameters
import Langlands.TraceFormula.Ordinary.WeightedCharacter.CommonUnitary
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RealNormalization

/-! # Real normalized intertwining operators for a gallery of parabolics -/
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

section
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- Iwasawa decompositions for all parabolics with the chosen Levi. -/
def GalleryIwasawa (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (K : OpenSubgroup (rationalPoints G)) : Prop :=
  ∀ (x : GalleryVertex χ) (g : rationalPoints G),
    ∃ p : parabolic x.val, ∃ k : K, g = (p : rationalPoints G) * k

/-- Choices shared by the compact pictures, including the base unitary twist. -/
structure GalleryModels (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) where
  hG : IsConnectedReductive G
  K : OpenSubgroup (rationalPoints G)
  hK : IsCompact (K : Set (rationalPoints G))
  hPK : GalleryIwasawa χ K
  A : SmoothRep.{0, u, uV} ℂ (levi χ)
  D : LeviNormalization χ A
  B : InvariantPositiveForm A.representation
  z : unitaryUnramifiedCharacters (normCharacters χ)

namespace GalleryModels

variable {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G} (M : GalleryModels.{u,uV} χ)

/-- The common family of twists, with unitarity forgotten. -/
def twist := unitaryToUnramified (parameterScheme χ) ∘ galleryUnitary (parameterScheme χ)
  (parameterScheme_isConnectedReductive χ M.hG) M.z

/-- The normed compact picture at one vertex. -/
abbrev model (x : GalleryVertex χ) :=
  CompactPictureNormed (commonDecomposition χ x.val x.property) M.K M.hK M.A M.B

/-- A rational continuation with its quotient Haar measure. -/
abbrev Pair (x y : GalleryVertex χ) :=
  ContinuedPair χ M.hG M.K M.hK x.val x.property (M.hPK x) y.val y.property (M.hPK y) M.A

variable {x y : GalleryVertex χ}

/-- The continued operator transported to the normed pictures. -/
def operator (p : M.Pair x y) (a : p.regularRegion) : M.model x →ₗ[ℂ] M.model y :=
  let i := toNormed (commonDecomposition χ x.val x.property) M.K M.hK M.A M.B
  let j := toNormed (commonDecomposition χ y.val y.property) M.K M.hK M.A M.B
  j.toLinearMap.comp ((p.presentation.continuedOperator a).comp i.symm.toLinearMap)

/-- The real normalization in the chosen common coordinates. -/
abbrev Normalized (p : M.Pair x y) (q : M.Pair y x)
    (weight c : GalleryParameter (parameterScheme χ) → ℂ)
    (N : GalleryParameter (parameterScheme χ) → M.model x ≃ₗᵢ[ℂ] M.model y) : Prop :=
  RealNormalization M.twist (M.operator p) (M.operator q) weight c N

/-- The rational weight is the inverse scalar in both orders. The same
regular fraction computes the weight on the whole real parameter space. -/
def WeightFormula (p : M.Pair x y) (q : M.Pair y x)
    (weight : GalleryParameter (parameterScheme χ) → ℂ) : Prop :=
  let L := parameterScheme χ
  let hp := parameterProjection_continuous χ
  let hL := parameterScheme_isConnectedReductive χ M.hG
  let R := unramifiedRegularFunctions (normCharacters χ)
  let inc := algebraMap R (rationalUnramifiedFunctionField L hp hL)
  let V := CompactInductionPicture (commonDecomposition χ x.val x.property) M.K M.A
  let W := CompactInductionPicture (commonDecomposition χ y.val y.property) M.K M.A
  ∃ (qs : List (RationalUnitaryBasisPole L)) (m d : R),
    let Q := rationalUnitaryPoleProduct L qs
    let mu := inc (Q ^ 2 * m) / inc d
    (∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ), ℓ v = 1 → mu =
      (continuedCompositeRationalScalar L hp hL p.presentation q.presentation
        p.nonempty_region q.nonempty_region v ℓ)⁻¹) ∧
    (∀ (w : W) (ℓ : W →ₗ[ℂ] ℂ), ℓ w = 1 → mu =
      (continuedCompositeRationalScalar L hp hL q.presentation p.presentation
        q.nonempty_region p.nonempty_region w ℓ)⁻¹) ∧
    TorusNormalization.{0} (unitaryToUnramified L) (M.operator p) (M.operator q) Q m d ∧
    ∀ a, weight a = Q.val (M.twist a) ^ 2 * (m.val (M.twist a) / d.val (M.twist a))

end GalleryModels
end

/-- The pictures are nonzero, and every choice of continued operators in
both directions admits a real normalization with the rational weight. -/
def GalleryOperatorsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G},
    (∀ K, GalleryCompact χ K → GalleryIwasawa χ K) ∧
    (∀ A : SmoothRep.{0,u,uV} ℂ (levi χ), LeviNormalization χ A →
      Nonempty (InvariantPositiveForm A.representation)) ∧
    ∀ M : GalleryModels.{u,uV} χ,
      (∀ x, Nontrivial (M.model x)) ∧
      (∀ x y, Nonempty (M.Pair x y)) ∧
      (∀ x y (p : M.Pair x y), Dense {a | M.twist a ∈ p.regularRegion} ∧
        IsOpen {a | M.twist a ∈ p.regularRegion}) ∧
      ∀ x y (p : M.Pair x y) (q : M.Pair y x),
        ∃ weight c N, M.WeightFormula p q weight ∧ M.Normalized p q weight c N

end Langlands.TraceFormula.Ordinary.WeightedCharacter
