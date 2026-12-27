import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylStabilizerUnitary
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylStabilizerGroup
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylSpan

/-! # Projective Weyl action on semistandard normalized induction -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel

open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
open Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

open WeylOrbits WeylSections WeylDescent InvariantComparison Association

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}
  {hG : IsConnectedReductive G}
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu

set_option hygiene false in
local notation "Reps" => InvariantComparison.Representatives.{u, uV} a ha mu

/-- Stabilizer terms are implemented by a normalized projective action.
The stabilizer sum on a rank-one tensor is the sum of its translates. -/
def WeylStabilizerActionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G)
    (T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F)))
    [∀ p, IsAffine (T p).X.left]
    (a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme) (ha : ∀ p, IsSplitComponent (a p))
    [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
    [∀ p, (rationalPoints.map (a p)).range.Normal]
    [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
    [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
    (mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p)))
    [∀ p, (mu p).IsHaarMeasure] (d : ∀ p : SemistandardSpectralIndex i, CompactData p)
    (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)
    [∀ p, (mu p).IsInvInvariant]
    (hdelta : ∀ p : SemistandardSpectralIndex i, ModularNormalization p),
    SourceMeasure.IntrinsicQuotientNormalization a mu d →
    ∀ (t : Theta), (RenardCartan.splitValuationImage (a t.1)).FiniteIndex →
    ∀ (A : Reps t) (lift : WeylClasses C t → C.Lift t t.1),
      (∀ w, liftClass (d t.1) (C.centralizer_le t.1) (lift w) = w) →
      ∀ [Finite (relativeWeylGroup i)] [Group (InducingStabilizer C t lift A)],
        StabilizerMultiplication C t lift A →
        ∀ b : InvariantPositiveForm A.val.obj.representation,
          let E := fiberInduction t A
          let B := fiberInductionForm hG d hdelta t A b
          let e := fiberTensors hG d hdelta t A
          letI := Fintype.ofFinite (InducingStabilizer C t lift A)
          ∃ U : WeylAction (InducingStabilizer C t lift A) B.NormedCarrier,
            (∀ w g x, U.op w (E.representation g x) = E.representation g (U.op w x)) ∧
            (∀ w, ∃ V : E.representation.Equiv E.representation, (∀ x, U.op w x = V x) ∧
              ∀ z, e (stabilizerTerm C t (lift w.val) A z) =
                coefficientTensorCongr (A := E) (B := E) V (e z)) ∧
            ∀ v y x : E, coefficientTensorToEnd E (e (stabilizerSum C t lift A
              (e.symm (v ⊗ₜ[ℂ] B.toSmoothDual E.isSmooth y)))) x = U.rankSum v y x

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
