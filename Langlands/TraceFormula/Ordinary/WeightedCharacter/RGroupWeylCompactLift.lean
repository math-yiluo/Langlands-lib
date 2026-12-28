import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylIntrinsicTensor
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionTargetValue
import Langlands.Representation.Plancherel.NormalizedProductCompactTensor

/-! # Continuous evaluations of individual semistandard Weyl intertwiners -/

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

/-- On the unitary torus, factor an actual comparison into individual
intertwiners. All scalar evaluations of the first on compact sections
are continuous in a single open neighborhood of the trivial parameter. -/
def WeylCompactLiftStatement : Prop :=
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
    let Z := Fin (rationalImageRank m.scheme) → Circle
    let A := unitaryOrbitParameterRepresentative m.normCharacters π m.unitaryCoordinates.toMulEquiv
    let B := fun z : Z => (conjugateBase hP d.compact n (A z).val).obj
    let I := normalizedInductionFunctor (decomposition p) (isClosed_radical p)
    let J := normalizedInductionFunctor (decomposition q) (isClosed_radical q)
    let κ := fun z : Z => unramifiedNormalizedInductionCompactEquiv (decomposition p) d.compact
      (isClosed_radical p) (isClosed_parabolic p) d.isCompact d.factorization m.normCharacters
      m.continuous_normCharacters d.projection_continuous
      (unitaryTorusParameter m.normCharacters m.unitaryCoordinates.toMulEquiv z) π.obj
    ∃ (U : ∀ z : Z, (I.obj (A z).val.obj).representation.Equiv (J.obj (B z)).representation)
      (V : ∀ z : Z, (I.obj (A z).val.obj.contragredient).representation.Equiv
        (J.obj (B z).contragredient).representation) (O : Set Z),
      IsOpen O ∧ 1 ∈ O ∧
      (∀ z x y, T (A z) (intrinsicTensor d (A z).val.obj (x ⊗ₜ[ℂ] y)) =
        intrinsicTensor d' (B z) (U z x ⊗ₜ[ℂ] V z y)) ∧
      ∀ (x : CompactInductionPicture (decomposition p) d.compact π.obj)
        (k : d'.compact) (φ : Module.Dual ℂ π.obj),
        ContinuousOn (fun z => φ (Induction.eval (parabolic q)
          (inducingRepresentation (decomposition q) (isClosed_radical q) (B z))
          (U z ((κ z).symm x)) (k : rationalPoints G))) O

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
