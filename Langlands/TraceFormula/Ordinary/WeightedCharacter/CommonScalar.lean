import Langlands.TraceFormula.Ordinary.WeightedCharacter.CommonRegular
import Langlands.Representation.Plancherel.StandardInductionScalarSymmetry

/-! # The common rational scalar of both orders of standard intertwining -/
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

/-- Both orders have the same nonzero rational scalar, independent of the
normalized coefficient and strictly positive wherever both continuations
are regular on the unitary torus. -/
def CommonScalarStatement : Prop :=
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
    (_D : LeviNormalization χ A) (_b : InvariantPositiveForm A.representation)
    (p : ContinuedPair χ hG K hK x.val x.property hxK y.val y.property hyK A)
    (q : ContinuedPair χ hG K hK y.val y.property hyK x.val x.property hxK A),
    let L := parameterScheme χ
    let hp := parameterProjection_continuous χ
    let hL := parameterScheme_isConnectedReductive χ hG
    let R := unramifiedRegularFunctions (normCharacters χ)
    let inc := algebraMap R (rationalUnramifiedFunctionField L hp hL)
    let V := CompactInductionPicture (commonDecomposition χ x.val x.property) K A
    let W := CompactInductionPicture (commonDecomposition χ y.val y.property) K A
    ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧
      (∀ z : ↥(p.regularRegion ∩ q.regularRegion),
        b.val z.val ≠ 0 ∧
        p.presentation.continuedComposite q.presentation z =
          (a.val z.val / b.val z.val) • (LinearMap.id : Module.End ℂ V) ∧
        q.presentation.continuedComposite p.presentation ⟨z.val, z.property.2, z.property.1⟩ =
          (a.val z.val / b.val z.val) • (LinearMap.id : Module.End ℂ W)) ∧
      (∀ z : unitaryUnramifiedCharacters (normCharacters χ),
        unitaryParameter χ z ∈ p.regularRegion → unitaryParameter χ z ∈ q.regularRegion →
        ∃ r : ℝ, 0 < r ∧ a.val (unitaryParameter χ z) / b.val (unitaryParameter χ z) = (r : ℂ)) ∧
      (∀ (v : V) (ℓ : V →ₗ[ℂ] ℂ), ℓ v = 1 →
        continuedCompositeRationalScalar L hp hL p.presentation q.presentation
          p.nonempty_region q.nonempty_region v ℓ = inc a / inc b) ∧
      (∀ (w : W) (m : W →ₗ[ℂ] ℂ), m w = 1 →
        continuedCompositeRationalScalar L hp hL q.presentation p.presentation
          q.nonempty_region p.nonempty_region w m = inc a / inc b)

end Langlands.TraceFormula.Ordinary.WeightedCharacter
