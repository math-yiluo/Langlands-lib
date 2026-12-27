import Langlands.TraceFormula.Ordinary.WeightedCharacter.WallCompact
import Langlands.Representation.Plancherel.ActualCommonLeviCompactNorm

/-! # Hermitian adjunction for common-Levi operators at irreducible unitary twists -/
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

/-- At a common regular unitary twist with irreducible inductions,
the two continued operators are adjoints for the probability compact forms. -/
def CommonAdjointStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    (hG : IsConnectedReductive G)
    (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
    (x y : GalleryVertex χ)
    (hxK : ∀ g : rationalPoints G, ∃ p : parabolic x.val, ∃ k : K, g = (p : rationalPoints G) * k)
    (hyK : ∀ g : rationalPoints G, ∃ p : parabolic y.val, ∃ k : K, g = (p : rationalPoints G) * k)
    (A : SmoothRep.{0, u, uV} ℂ (levi χ)) [Nontrivial A]
    (_hadm : A.IsAdmissible) (b : InvariantPositiveForm A.representation)
    (p : ContinuedPair χ hG K hK x.val x.property hxK y.val y.property hyK A)
    (q : ContinuedPair χ hG K hK y.val y.property hyK x.val x.property hxK A)
    (z : unitaryUnramifiedCharacters (normCharacters χ))
    (hp : unitaryParameter χ z ∈ p.regularRegion) (hq : unitaryParameter χ z ∈ q.regularRegion),
    let B := twistObject χ (unitaryParameter χ z) A
    let d := commonDecomposition χ x.val x.property
    let e := commonDecomposition χ y.val y.property
    ((normalizedInductionFunctor d (radical_isClosed x.val)).obj B).IsIrreducible →
    ((normalizedInductionFunctor e (radical_isClosed y.val)).obj B).IsIrreducible →
    ∀ (v : CompactInductionPicture d K A) (w : CompactInductionPicture e K A),
      compactPictureHermitianPairing e K hK A b w
        (p.presentation.continuedOperator ⟨unitaryParameter χ z, hp⟩ v) =
      compactPictureHermitianPairing d K hK A b
        (q.presentation.continuedOperator ⟨unitaryParameter χ z, hq⟩ w) v

end Langlands.TraceFormula.Ordinary.WeightedCharacter
