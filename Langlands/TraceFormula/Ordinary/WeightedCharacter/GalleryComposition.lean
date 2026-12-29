import Langlands.TraceFormula.Ordinary.WeightedCharacter.GalleryOperators

/-! # Composition in the normed gallery models -/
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

/-- The same positive scalar that compares the unnormalized compositions
on the regular locus gives the weight law on the entire real parameter space. -/
def GalleryCompositionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {a : T.toGrp ⟶ parameterScheme χ}
    (_ha : IsSplitComponent a) (M : GalleryModels.{u,uV} χ)
    (x y z : GalleryVertex χ), IsDistanceAdditive x.val y.val z.val →
    ∀ (p : M.Pair x y) (q : M.Pair y z) (r : M.Pair x z),
    ∃ k : ℝ≥0, 0 < k ∧
      (∀ a (hp : a ∈ p.regularRegion) (hq : a ∈ q.regularRegion) (hr : a ∈ r.regularRegion),
        (M.operator q ⟨a, hq⟩).comp (M.operator p ⟨a, hp⟩) = (k : ℂ) • M.operator r ⟨a, hr⟩) ∧
      ∀ (p' : M.Pair y x) (q' : M.Pair z y) (r' : M.Pair z x) b d f c e g U V N,
        M.Normalized p p' b c U → M.Normalized q q' d e V → M.Normalized r r' f g N →
        (∀ t, f t = (k : ℂ) ^ 2 * b t * d t) ∧
        ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ t,
          (k : ℂ) * c t * e t = ε * g t ∧ ∀ v, V t (U t v) = ε • N t v

end Langlands.TraceFormula.Ordinary.WeightedCharacter
