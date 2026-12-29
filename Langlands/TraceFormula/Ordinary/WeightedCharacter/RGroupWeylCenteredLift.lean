import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylCompactLift
/-! # Centering Weyl intertwiners at an arbitrary inducing representative -/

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

/-- Factor the given comparison at a chosen representative. Place the first
factor in a family over its literal unitary twists with continuous compact
evaluations near the identity and agreement there in compact coordinates. -/
def WeylCenteredLiftStatement : Prop :=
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
    ∀ A : UnitaryOrbitRepresentative m.normCharacters π,
    let B := (conjugateBase hP d.compact n A.val).obj
    let Az := unitaryOrbitParameterRepresentative m.normCharacters A.val m.unitaryCoordinates.toMulEquiv
    let Bz := fun z : Z => (conjugateBase hP d.compact n (Az z).val).obj
    let I := normalizedInductionFunctor (decomposition p) (isClosed_radical p)
    let J := normalizedInductionFunctor (decomposition q) (isClosed_radical q)
    let κ := normalizedInductionCompactEquiv (decomposition p) d.compact
      (isClosed_radical p) (isClosed_parabolic p) d.isCompact d.factorization A.val.obj
    let κz := fun z : Z => unramifiedNormalizedInductionCompactEquiv (decomposition p) d.compact
      (isClosed_radical p) (isClosed_parabolic p) d.isCompact d.factorization m.normCharacters
      m.continuous_normCharacters d.projection_continuous
      (unitaryTorusParameter m.normCharacters m.unitaryCoordinates.toMulEquiv z) A.val.obj
    ∃ (U : (I.obj A.val.obj).representation.Equiv (J.obj B).representation)
      (V : (I.obj A.val.obj.contragredient).representation.Equiv (J.obj B.contragredient).representation)
      (Uz : ∀ z : Z, (I.obj (Az z).val.obj).representation.Equiv (J.obj (Bz z)).representation)
      (O : Set Z), IsOpen O ∧ 1 ∈ O ∧
      (∀ x y, T A (intrinsicTensor d A.val.obj (x ⊗ₜ[ℂ] y)) =
        intrinsicTensor d' B (U x ⊗ₜ[ℂ] V y)) ∧
      ∀ (x : CompactInductionPicture (decomposition p) d.compact A.val.obj) (k : d'.compact),
        let f := fun z : Z => Induction.eval (parabolic q)
          (inducingRepresentation (decomposition q) (isClosed_radical q) (Bz z))
          (Uz z ((κz z).symm x)) (k : rationalPoints G)
        f 1 = Induction.eval (parabolic q)
          (inducingRepresentation (decomposition q) (isClosed_radical q) B)
          (U (κ.symm x)) (k : rationalPoints G) ∧
        ∀ φ : Module.Dual ℂ A.val.obj, ContinuousOn (fun z => φ (f z)) O

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
