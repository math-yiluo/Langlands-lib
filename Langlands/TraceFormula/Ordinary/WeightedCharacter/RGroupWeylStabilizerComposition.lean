import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylIsolation

/-! # Composition of the normalized comparisons on the inducing stabilizer -/

noncomputable section

set_option maxRecDepth 4096

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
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

/-- Stabilizer terms descend to the Weyl quotient and act on the product
fiber with the multiplication law of the rational normalizer. -/
def WeylStabilizerCompositionStatement : Prop :=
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
    (_hdelta : ∀ p : SemistandardSpectralIndex i, ModularNormalization p),
    SourceMeasure.IntrinsicQuotientNormalization a mu d →
    ∀ (t : Theta), (RenardCartan.splitValuationImage (a t.1)).FiniteIndex →
    ∀ A : Reps t,
      (∀ n n' : C.Lift t t.1,
        liftClass (d t.1) (C.centralizer_le t.1) n = liftClass (d t.1) (C.centralizer_le t.1) n' →
        ∀ z, stabilizerTerm C t n A z = stabilizerTerm C t n' A z) ∧
      (∀ n : C.Lift t t.1, n.val = 1 → FixesInducing C t n A ∧
        ∀ z, stabilizerTerm C t n A z = z) ∧
      ∀ m n k : C.Lift t t.1, k.val = m.val * n.val →
        FixesInducing C t m A → FixesInducing C t n A →
        FixesInducing C t k A ∧
        ∀ z, stabilizerTerm C t k A z = stabilizerTerm C t m A (stabilizerTerm C t n A z)

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
