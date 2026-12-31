import Langlands.TraceFormula.Ordinary.WeightedCharacter.GalleryFamily

/-! # The regular domain of the gallery operators -/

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

namespace GalleryModels.NormalizedPair

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G} {M : GalleryModels.{u,uV} χ}
  {x y : GalleryVertex χ} (D : M.NormalizedPair x y)

/-- Parameters where both presentations can be evaluated. -/
def regular : Set (GalleryParameter (parameterScheme χ)) :=
  {p | M.twist p ∈ D.forward.regularRegion ∧ M.twist p ∈ D.reverse.regularRegion}

/-- On `regular`, the continuous extension of the unnormalized forward operator. -/
def raw (p : GalleryParameter (parameterScheme χ)) :
    Completion (M.model x) →L[ℂ] Completion (M.model y) :=
  (D.c p)⁻¹ • (extendUnitary (D.U p)).toLinearIsometry.toContinuousLinearMap

/-- On `regular`, the inverse of the unnormalized forward operator. -/
def rawInv (p : GalleryParameter (parameterScheme χ)) :
    Completion (M.model y) →L[ℂ] Completion (M.model x) :=
  D.c p • (extendUnitary (D.U p)).symm.toLinearIsometry.toContinuousLinearMap

end GalleryModels.NormalizedPair

/-- The common regular locus is dense open. On it the extended raw maps
agree with the continuations and the operator ratio undoes the full shift. -/
def GalleryRegularStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G} (M : GalleryModels.{u,uV} χ),
    (∀ {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (L : E ≃L[ℝ] GalleryParameter (parameterScheme χ))
      {ι₀ : Type w} (s : Finset ι₀) (x : GalleryVertex χ) (J : ι₀ → GalleryVertex χ)
      (D : ∀ i, M.NormalizedPair x (J i)),
      let O := {p | ∀ i ∈ s, L p ∈ (D i).regular}
      Dense O ∧ IsOpen O) ∧
    ∀ (x y : GalleryVertex χ) (D : M.NormalizedPair x y) (p) (hp : p ∈ D.regular),
      D.c p ≠ 0 ∧ D.weight p ≠ 0 ∧
      (∀ z : M.model x, D.raw p z =
        (M.operator D.forward ⟨M.twist p, hp.1⟩ z : Completion (M.model y))) ∧
      (∀ z : M.model y, D.rawInv p z =
        D.weight p • (M.operator D.reverse ⟨M.twist p, hp.2⟩ z : Completion (M.model x))) ∧
      (∀ z, D.rawInv p (D.raw p z) = z) ∧ (∀ z, D.raw p (D.rawInv p z) = z) ∧
      ∀ q ∈ D.regular, (D.rawInv p).comp (D.raw q) = (D.c p / D.c q) •
        (extendUnitary (D.U p)).symm.toLinearIsometry.toContinuousLinearMap.comp
          (extendUnitary (D.U q)).toLinearIsometry.toContinuousLinearMap

end Langlands.TraceFormula.Ordinary.WeightedCharacter
