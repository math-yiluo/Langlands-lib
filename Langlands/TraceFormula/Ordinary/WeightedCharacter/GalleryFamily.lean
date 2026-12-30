import Langlands.TraceFormula.Ordinary.WeightedCharacter.GalleryArrangement
import Langlands.TraceFormula.Ordinary.WeightedCharacter.GalleryTransition
import Langlands.TraceFormula.Ordinary.WeightedCharacter.TraceChambers
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Completion

/-! # Normalized intertwining families on the completed compact pictures -/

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

/-- Extension of a unitary equivalence between the dense pictures. -/
def extendUnitary {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {W : Type w} [NormedAddCommGroup W] [InnerProductSpace ℂ W] (U : V ≃ₗᵢ[ℂ] W) :
    Completion V ≃ₗᵢ[ℂ] Completion W :=
  U.toLinearEquiv.extendOfIsometry Completion.toComplₗᵢ.toLinearMap
    Completion.toComplₗᵢ.toLinearMap Completion.denseRange_coe Completion.denseRange_coe
    (fun x => by simp)

namespace GalleryModels

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G} (M : GalleryModels.{u,uV} χ)

/-- A choice of both continuations with the rational weight, the common
real multiplier and the normalized unitary on the dense models. -/
structure NormalizedPair (x y : GalleryVertex χ) where
  forward : M.Pair x y
  reverse : M.Pair y x
  weight : GalleryParameter (parameterScheme χ) → ℂ
  c : GalleryParameter (parameterScheme χ) → ℂ
  U : GalleryParameter (parameterScheme χ) → M.model x ≃ₗᵢ[ℂ] M.model y
  formula : M.WeightFormula forward reverse weight
  normalized : M.Normalized forward reverse weight c U

end GalleryModels

/-- The completed family inherited from any such choices satisfies the
rank-one transition identities and acts analytically on smooth vectors. -/
def GalleryFamilyStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {j : T.toGrp ⟶ parameterScheme χ},
    IsSplitComponent j → ∀ M : GalleryModels.{u,uV} χ, GalleryCompact χ M.K →
    (∀ x y, Nonempty (M.NormalizedPair x y)) ∧
    ∀ {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (R : Finset E) (a : Submodule ℝ E) (J : Finset E → GalleryVertex χ)
      (L : StrongDual ℝ a ≃L[ℝ] GalleryParameter (parameterScheme χ)),
    GalleryArrangement M.hG χ R a J L → ∀ P ∈ parabolics R a,
    ∀ D : ∀ S, M.NormalizedPair (J P) (J S),
    let N := fun S (p : StrongDual ℝ a) => extendUnitary ((D S).U (L p))
    TraceChambers.RankOneTransitions R a N ∧
    (∀ S p (z : M.model (J P)), N S p z = ((D S).U (L p) z : Completion (M.model (J S)))) ∧
    (∀ S p (z : M.model (J S)), (N S p).symm z =
      (((D S).U (L p)).symm z : Completion (M.model (J P)))) ∧
    (∀ S (z : M.model (J P)), AnalyticOnNhd ℝ (fun p => N S p z) Set.univ) ∧
    (∀ S (z : M.model (J S)), AnalyticOnNhd ℝ (fun p => (N S p).symm z) Set.univ) ∧
    ∀ Q ∈ parabolics R a, ∀ S ∈ parabolics R a, ∀ v : a, IsAdjacentAlong R a Q S v →
      ∀ p q : StrongDual ℝ a, p v = q v →
        (D Q).c (L p) * (D S).c (L q) = (D Q).c (L q) * (D S).c (L p) ∧
        (D Q).weight (L p) * (D S).weight (L q) = (D Q).weight (L q) * (D S).weight (L p)

end Langlands.TraceFormula.Ordinary.WeightedCharacter
