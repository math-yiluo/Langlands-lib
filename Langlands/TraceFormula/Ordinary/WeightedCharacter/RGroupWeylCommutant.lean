import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylStabilizerGroup
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylStabilizerUnitary
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupQuotient
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardCompactAt
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardModularNormalizationProof

/-! # The commutant of a semistandard discrete-series induction -/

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

/-- The self-intertwiners of normalized induction are spanned by the
projective operators attached to the inducing stabilizer. -/
def WeylCommutantStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G)
    (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice S) (hν : IsGenericCocharacter i ν)
    (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
    (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
    (_hvertex : WeakExpansion.IsSpecialVertexCompact ν hi K)
    (T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F)))
    (a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme) (ha : ∀ p, IsSplitComponent (a p)),
    letI _hN (p : SemistandardSpectralIndex i) : ((chosenLeviModel p).splitCenter (a p)).Normal :=
      Subgroup.normal_of_le_center ((chosenLeviModel p).splitCenter_le_center (a p) (ha p))
    letI _hMeas (p : SemistandardSpectralIndex i) :
        MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p)) := borel _
    letI _hBorel (p : SemistandardSpectralIndex i) :
        BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p)) := ⟨rfl⟩
    let mu (p : SemistandardSpectralIndex i) := (chosenLeviModel p).sourceQuotientHaar (a p) K hK
    letI _hHaar (p : SemistandardSpectralIndex i) : (mu p).IsHaarMeasure :=
      (chosenLeviModel p).sourceQuotientHaar_isHaar (a p) K hK
    let d := CompactData.atMinimalIwasawa hG hi hν hK hPK
    let hdelta := rationalSemistandardModularNormalization hG hi
    Nonempty (WeylSectionComparisonData.{u, uV} a ha mu d hG) ∧
    ∀ (C : WeylSectionComparisonData.{u, uV} a ha mu d hG) (t : RationalSemistandardTheta.{u, uV} a ha mu),
      ∃ lift : WeylClasses C t → C.Lift t t.1,
        (∀ w, liftClass (d t.1) (C.centralizer_le t.1) (lift w) = w) ∧
        ∀ A : InvariantComparison.Representatives.{u, uV} a ha mu t,
          let E := fiberInduction t A
          Nontrivial E ∧ IsUnitarizable A.val.obj.representation ∧
          ∃ _ : Group (InducingStabilizer C t lift A), StabilizerMultiplication C t lift A ∧
            ∀ b : InvariantPositiveForm A.val.obj.representation,
              let B := fiberInductionForm hG d hdelta t A b
              let e := fiberTensors hG d hdelta t A
              ∃ U : WeylAction (InducingStabilizer C t lift A) B.NormedCarrier,
                (∀ w, ∃ V : E.representation.Equiv E.representation, (∀ x, U.op w x = V x) ∧
                  ∀ z, e (stabilizerTerm C t (lift w.val) A z) =
                    coefficientTensorCongr (A := E) (B := E) V (e z)) ∧
                ∀ L : Module.End ℂ E, (∀ g x, L (E.representation g x) = E.representation g (L x)) ↔
                  L ∈ Submodule.span ℂ (Set.range U.op)

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
