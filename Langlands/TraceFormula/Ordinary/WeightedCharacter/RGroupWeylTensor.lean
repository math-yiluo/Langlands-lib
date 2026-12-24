import Langlands.Representation.Plancherel.ActualCommonLeviCoherenceStatement
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Tensor factors of regular common-Levi comparisons -/

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

open Langlands.Plancherel Langlands.Aubert.General Langlands.Induction
open ActualCommonLeviCoherence

open StandardIntertwining DynamicOppositeStandardIntertwining
open DynamicCommonLeviComposition DynamicCommonLeviCompact DynamicCommonLeviContinuation
open ActualCommonLeviTensor ActualCommonLeviCompactTensor ActualCommonLeviRationalTensor
open ActualCommonLeviV3 UnramifiedOperatorFamily

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel

/-- Relative to the indicated identifications of two spaces with tensor
products, the map comes from a pair of linear maps on the factors. -/
def MapsTensorFactors {V W X Y E L : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup L] [Module ℂ L]
    (e : V ⊗[ℂ] W ≃ₗ[ℂ] E) (e' : X ⊗[ℂ] Y ≃ₗ[ℂ] L) (T : E → L) : Prop :=
  ∃ (f : V →ₗ[ℂ] X) (g : W →ₗ[ℂ] Y),
    ∀ v w, T (e (v ⊗ₜ[ℂ] w)) = e' (f v ⊗ₜ[ℂ] g w)

/-- The regular common-Levi comparison factors on every unitary fiber,
including those outside the genuine generic locus. -/
def WeylTensorStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hG : IsConnectedReductive G)
    (A : SmoothRep.{0, u, uV} ℂ (levi χ))
    (C : Subgroup (levi χ)) [C.Normal] (hC : C ≤ Subgroup.center (levi χ))
    [MeasurableSpace (levi χ ⧸ C)] [BorelSpace (levi χ ⧸ C)]
    (qMeasure : Measure (levi χ ⧸ C)) [qMeasure.IsHaarMeasure] [qMeasure.IsInvInvariant]
    (hsq : IsSquareIntegrableModCentralSubgroup C hC A.representation qMeasure)
    (hi : A.representation.IsIrreducible)
    (K : OpenSubgroup (RationalPoint F G.X))
    (hK : IsCompact (K : Set (RationalPoint F G.X)))
    (P Q : ParabolicPresentation χ K)
    (T : UnitaryComparisonFamily χ A P.cocharacter P.centralizer_eq
      Q.cocharacter Q.centralizer_eq),
    IsActualNormalizedComparison χ hG A C hC qMeasure hsq hi K hK P Q T →
    ∀ z : unitaryUnramifiedCharacters (normCharacters χ),
      MapsTensorFactors
        (tensorEquiv χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa A
          (unitaryParameter χ z)).toLinearEquiv
        (tensorEquiv χ hG K hK Q.cocharacter Q.centralizer_eq Q.iwasawa A
          (unitaryParameter χ z)).toLinearEquiv (T z)

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
