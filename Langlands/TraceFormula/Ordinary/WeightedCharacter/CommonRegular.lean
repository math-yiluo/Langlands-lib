import Langlands.TraceFormula.Ordinary.WeightedCharacter.WallCompact
import Langlands.Representation.Plancherel.ActualConjugateLeviCoherenceStatement
import Langlands.Representation.Plancherel.DynamicOppositeUnitaryNonnegativity

/-! # Adjunction and the norm identity throughout the common regular unitary locus -/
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

/-- For square-integrable inducing data the two operators are adjoints even at
reducible regular unitary points. Any scalar composite is strictly positive
and rescales the compact form by that scalar. -/
def CommonRegularStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    (hG : IsConnectedReductive G)
    (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
    (x y : GalleryVertex χ)
    (hxK : ∀ g : rationalPoints G, ∃ p : parabolic x.val, ∃ k : K, g = (p : rationalPoints G) * k)
    (hyK : ∀ g : rationalPoints G, ∃ p : parabolic y.val, ∃ k : K, g = (p : rationalPoints G) * k)
    (A : SmoothRep.{0, u, uV} ℂ (levi χ))
    (_D : LeviNormalization χ A) (b : InvariantPositiveForm A.representation)
    (p : ContinuedPair χ hG K hK x.val x.property hxK y.val y.property hyK A)
    (q : ContinuedPair χ hG K hK y.val y.property hyK x.val x.property hxK A)
    (z : unitaryUnramifiedCharacters (normCharacters χ))
    (hp : unitaryParameter χ z ∈ p.regularRegion) (hq : unitaryParameter χ z ∈ q.regularRegion),
    let d := commonDecomposition χ x.val x.property
    let e := commonDecomposition χ y.val y.property
    let T := p.presentation.continuedOperator ⟨unitaryParameter χ z, hp⟩
    let S := q.presentation.continuedOperator ⟨unitaryParameter χ z, hq⟩
    (∀ (v : CompactInductionPicture d K A) (w : CompactInductionPicture e K A),
      compactPictureHermitianPairing e K hK A b w (T v) =
      compactPictureHermitianPairing d K hK A b (S w) v) ∧
    ∀ s : ℂ, S.comp T = s • LinearMap.id →
      (∃ r : ℝ, 0 < r ∧ s = (r : ℂ)) ∧
      ∀ v v' : CompactInductionPicture d K A,
        compactPictureHermitianPairing e K hK A b (T v) (T v') =
        s * compactPictureHermitianPairing d K hK A b v v'

end Langlands.TraceFormula.Ordinary.WeightedCharacter
