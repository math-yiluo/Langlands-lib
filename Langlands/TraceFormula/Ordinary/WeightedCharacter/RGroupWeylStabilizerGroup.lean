import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylIsolation

/-! # Multiplication of the relative Weyl classes fixing an inducing representation -/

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

/-- The relative Weyl classes whose chosen lift fixes the inducing class. -/
abbrev InducingStabilizer (C : WeylSectionComparisonData.{u, uV} a ha mu d hG) (t : Theta)
    (lift : WeylClasses C t → C.Lift t t.1) (A : Reps t) :=
  {w : WeylClasses C t // FixesInducing C t (lift w) A}

/-- The identity and products are represented by the identity and products
of rational normalizer elements. -/
def StabilizerMultiplication (C : WeylSectionComparisonData.{u, uV} a ha mu d hG) (t : Theta)
    (lift : WeylClasses C t → C.Lift t t.1) (A : Reps t) [Group (InducingStabilizer C t lift A)] :
    Prop :=
  (∃ n : C.Lift t t.1, n.val = 1 ∧ liftClass (d t.1) (C.centralizer_le t.1) n =
    (1 : InducingStabilizer C t lift A).val) ∧
  ∀ w v : InducingStabilizer C t lift A, ∃ n : C.Lift t t.1,
    n.val = (lift w.val).val * (lift v.val).val ∧
    liftClass (d t.1) (C.centralizer_le t.1) n = (w * v).val

/-- The stabilizing property descends to the left Levi quotient, where
multiplication of compact lifts gives a group structure on the stabilizer. -/
def WeylStabilizerGroupStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G)
    (T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F)))
    (a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme) (ha : ∀ p, IsSplitComponent (a p))
    [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
    [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
    [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
    (mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p)))
    [∀ p, (mu p).IsHaarMeasure] (d : ∀ p : SemistandardSpectralIndex i, CompactData p)
    (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)
    (t : Theta) (A : Reps t),
    (∀ n n' : C.Lift t t.1,
      liftClass (d t.1) (C.centralizer_le t.1) n = liftClass (d t.1) (C.centralizer_le t.1) n' →
        (FixesInducing C t n A ↔ FixesInducing C t n' A)) ∧
    ∀ (lift : WeylClasses C t → C.Lift t t.1),
      (∀ w, liftClass (d t.1) (C.centralizer_le t.1) (lift w) = w) →
      ∃ _ : Group (InducingStabilizer C t lift A), StabilizerMultiplication C t lift A

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
