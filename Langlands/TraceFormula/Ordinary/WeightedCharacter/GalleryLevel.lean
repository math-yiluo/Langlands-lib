import Langlands.TraceFormula.Ordinary.WeightedCharacter.GalleryTrace
import Langlands.TraceFormula.Ordinary.WeightedCharacter.FixedLevel

/-! # Half-shifted operator limits on finite levels -/

noncomputable section

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

universe u uV v w

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands Langlands.Plancherel Langlands.GMFamily UniformSpace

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

open Filter _root_.Topology

open Langlands.Analysis.OperatorIdeals TraceChambers

open FixedLevel BanachWeight OperatorNormalization

/-- On any finite level of original model vectors, the normalized and
half-shifted raw ratios have the same operator norm limit after weighting
at regular parameters. The normalized limit also exists at singular points. -/
def GalleryLevelStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {j : T.toGrp ⟶ parameterScheme χ},
    IsSplitComponent j → ∀ M : GalleryModels.{u,uV} χ, GalleryCompact χ M.K →
    ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (R : Finset E) (a : Submodule ℝ E) (J : Finset E → GalleryVertex χ)
      (L : StrongDual ℝ a ≃L[ℝ] GalleryParameter (parameterScheme χ)),
    IsRootSet R → IsLeviSpace R a → GalleryArrangement M.hG χ R a J L → ∀ P ∈ parabolics R a,
    ∀ D : ∀ S, M.NormalizedPair (J P) (J S),
    let N := fun S (p : StrongDual ℝ a) => extendUnitary ((D S).U (L p))
    let H := Completion (M.model (J P))
    ∀ (V : Submodule ℂ H) [FiniteDimensional ℂ V],
    (∀ z ∈ V, ∃ y : M.model (J P), (y : H) = z) →
    ∀ x : StrongDual ℝ a,
    let B := fun S d => (shift a N x S d).comp (project V)
    let W := limitOp R a B
    let U := fun S (d : StrongDual ℝ a) =>
      ((D S).rawInv (L x)).comp ((D S).raw (L (x + d)))
    let m := fun S (p : StrongDual ℝ a) => (D S).weight (L p)
    let C := fun S (d : StrongDual ℝ a) =>
      (m S (x + (2 : ℝ)⁻¹ • d) / m S x) • (U S d).comp (project V)
    (∀ S ∈ parabolics R a, AnalyticAt ℝ (B S) 0) ∧
    Tendsto (weightedSum R a B) (𝓝[regular R a] 0) (𝓝 W) ∧
    (∀ z ∈ V, Tendsto (fun d => weightedSum R a (shift a N x) d z)
      (𝓝[regular R a] 0) (𝓝 (W z))) ∧
    ((∀ S ∈ parabolics R a, L x ∈ (D S).regular) →
      Tendsto (weightedSum R a C) (𝓝[regular R a] 0) (𝓝 W)) ∧
    (a = centralSpace R → W = project V) ∧
    ∀ I : H →L[ℂ] H, (project V).comp I = I →
      IsTraceClass I ∧ IsTraceClass (W.comp I) ∧
        operatorTrace (W.comp I) = weight R a (traced a N (fun _ => I) x)

end Langlands.TraceFormula.Ordinary.WeightedCharacter
