import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylTensor
import Langlands.Representation.Plancherel.ActualConjugateLeviCoherenceStatement

/-! # Tensor factors after translation between conjugate Levi subgroups -/

noncomputable section

set_option maxHeartbeats 6000000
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
open ActualCommonLeviV3 (unitaryParameter)
open ActualConjugateLeviCoherence ActualParabolicTranslation ActualParabolicUnitaryTranslation
open ActualConjugateLeviV3 (unitaryConjugateParameter)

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

set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => (χ ≫ (G.innerIso (g : RationalPoint F G.X)).hom)
set_option hygiene false in
local notation "Ag" => conjugateRepresentation χ (g : RationalPoint F G.X) A

/-- Unitary translated comparisons respect the two tensor factors, at
arbitrary unitary twists and arbitrary parabolics of the respective Levis. -/
def WeylTranslatedTensorStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hG : IsConnectedReductive G) (A : SmoothRep.{0, u, uV} ℂ (levi χ))
    (K : OpenSubgroup (RationalPoint F G.X)) (hK : IsCompact (K : Set (RationalPoint F G.X)))
    (g : K) (d : LeviNormalization χ A) (dg : LeviNormalization χg Ag)
    (P : ParabolicPresentation χ K) (Q : ParabolicPresentation χg K)
    (U : ActualComparison χ hG A K hK g d dg P Q)
    (z : unitaryUnramifiedCharacters (normCharacters χ)),
    MapsTensorFactors
      (tensorEquiv χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa A
        (unitaryParameter χ z)).toLinearEquiv
      (tensorEquiv χg hG K hK Q.cocharacter Q.centralizer_eq Q.iwasawa Ag
        (unitaryParameter χg (unitaryConjugateParameter χ (g : RationalPoint F G.X) z))).toLinearEquiv
      (U.val z).toLinearMap

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
