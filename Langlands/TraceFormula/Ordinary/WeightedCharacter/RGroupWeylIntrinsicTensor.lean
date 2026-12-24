import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylTranslatedTensor
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionStatement

/-! # Two tensor factors of an intrinsic semistandard Weyl comparison -/

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency.types true

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel Langlands.Induction
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

open WeylOrbits WeylSections WeylComparison ActualConjugateLeviCoherence

attribute [local instance]
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2

/-- Tensor coordinates on the coefficient fiber of an intrinsic parabolic. -/
def intrinsicTensor {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {S : CommGroupScheme (Spec (CommRingCat.of F))}
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {p : SemistandardSpectralIndex i}
    (d : CompactData p) (A : SmoothRep.{0, u, uV} ℂ (levi p)) :=
  letI := Induction.compactSpace_leftQuotient_of_compact_representatives (parabolic p)
    d.isCompact (fun x => by
      obtain ⟨q, k, hx⟩ := d.factorization x
      exact ⟨q, q.property, k, k.property, hx⟩)
  normalizedProductInductionTensorEquiv (decomposition p) (decomposition p)
    (isClosed_radical p) (isClosed_radical p) A A.contragredient

/-- Actual normalized comparisons, read in the two intrinsic coefficient fibers,
act separately on the normalized induction and the induction of the smooth dual. -/
def WeylIntrinsicTensorStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G)
    (p q : SemistandardSpectralIndex i) (m : LeviModel p) (d : CompactData p) (d' : CompactData q)
    (hP : torusCentralizer i ≤ p.levi) (n : CompactLift (p := p) (q := q) hP d.compact)
    (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))
    (r : CocharacterPresentation hG p) (r' : CocharacterPresentation hG q)
    (hK : d'.compact = d.compact) (D : LeviNormalization r.hom (dynamicInducing r π.obj))
    (T : WeylSections.ComparisonFamily m d hP n π),
    IsActualFamily m d d' hP n π r r' hK D T →
    ∀ A : UnitaryOrbitRepresentative m.normCharacters π,
      MapsTensorFactors (intrinsicTensor d A.val.obj).toLinearEquiv
        (intrinsicTensor d' (conjugateBase hP d.compact n A.val).obj).toLinearEquiv
        (T A).toLinearMap

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
