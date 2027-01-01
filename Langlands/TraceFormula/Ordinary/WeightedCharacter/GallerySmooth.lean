import Langlands.TraceFormula.Ordinary.WeightedCharacter.GalleryTrace
import Langlands.TraceFormula.Ordinary.WeightedCharacter.SmoothAxis

/-! # Smooth continuation of the half-shifted trace on a finite level -/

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

open scoped _root_.InnerProductSpace ContDiff
open FixedLevel

/-- For a smooth matrix family on a finite level of a common Levi gallery,
the normalized trace weight is the unique continuous extension of the
weighted limits of the half-shifted raw traces. -/
def GallerySmoothStatement : Prop :=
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
    ∀ (I : StrongDual ℝ a → H →L[ℂ] H) (n : WithTop ℕ∞),
    (∀ x, (project V).comp (I x) = I x ∧ (I x).comp (project V) = I x) →
    (∀ y z : V, ContDiff ℝ n (fun x => ⟪(y : H), I x (z : H)⟫_ℂ)) →
    let O := {x : StrongDual ℝ a | ∀ S ∈ parabolics R a, L x ∈ (D S).regular}
    let m := fun S (p : StrongDual ℝ a) => (D S).weight (L p)
    let U := fun (x : StrongDual ℝ a) S (d : StrongDual ℝ a) =>
      ((D S).rawInv (L x)).comp ((D S).raw (L (x + d)))
    let B := fun (x : StrongDual ℝ a) S d => operatorTrace ((U x S d).comp (I x))
    let W := fun x => weight R a (traced a N I x)
    Dense O ∧ IsOpen O ∧ (∀ x S d, IsTraceClass ((U x S d).comp (I x))) ∧
    ContDiff ℝ n W ∧
    (∀ x ∈ O, IsFamilyGerm R a (B x) ∧ IsFamilyGerm R a (galleryHalfShift a m x (B x)) ∧
      HasWeight R a (galleryHalfShift a m x (B x)) (W x)) ∧
    (∀ w, Continuous w → (∀ x ∈ O, HasWeight R a (galleryHalfShift a m x (B x)) (w x)) → w = W) ∧
    (a = centralSpace R → ∀ x, W x = operatorTrace (I x))

end Langlands.TraceFormula.Ordinary.WeightedCharacter
