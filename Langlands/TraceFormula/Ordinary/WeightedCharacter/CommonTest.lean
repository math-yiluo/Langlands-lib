import Langlands.TraceFormula.Ordinary.WeightedCharacter.WallCompact
import Langlands.Representation.Plancherel.ActualCommonLeviContinuedTests
import Langlands.Representation.Plancherel.DynamicOppositeHermitianAdjunctionStatement

/-! # Positive Hermitian tests for two parabolics with a common Levi -/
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

  hermitianAdjunctionPointMeasurable hermitianAdjunctionPointBorel

/-- Fixed compact sections detect both directions by the same positive
Hermitian coefficient on their respective regular loci. -/
def CommonTestStatement : Prop :=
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
    (b : InvariantPositiveForm A.representation),
    ∃ (v : CompactInductionPicture (commonDecomposition χ x.val x.property) K A)
      (w : CompactInductionPicture (commonDecomposition χ y.val y.property) K A)
      (a : ℝ), 0 < a ∧
      (∀ (p : ContinuedPair χ hG K hK x.val x.property hxK y.val y.property hyK A)
        (z : p.regularRegion),
        compactPictureHermitianPairing (commonDecomposition χ y.val y.property) K hK A b
          w (p.presentation.continuedOperator z v) = (a : ℂ)) ∧
      (∀ (q : ContinuedPair χ hG K hK y.val y.property hyK x.val x.property hxK A)
        (z : q.regularRegion),
        compactPictureHermitianPairing (commonDecomposition χ x.val x.property) K hK A b
          v (q.presentation.continuedOperator z w) = (a : ℂ))

end Langlands.TraceFormula.Ordinary.WeightedCharacter
