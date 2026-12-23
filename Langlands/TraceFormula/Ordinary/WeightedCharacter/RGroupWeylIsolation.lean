import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylPacket
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionParameters
import Langlands.Representation.Plancherel.SmoothOrbitSectionFiniteValues

/-! # Isolating the inducing stabilizer in a Weyl sum -/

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
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d

set_option hygiene false in
local notation "Reps" => InvariantComparison.Representatives.{u, uV} a ha mu

/-- A compact Weyl lift fixes the isomorphism class of the chosen inducing object. -/
def FixesInducing (C : WeylSectionComparisonData.{u, uV} a ha mu d hG) (t : Theta)
    (n : C.Lift t t.1) (A : Reps t) : Prop :=
  Nonempty ((C.representative t t.1 n A).val.obj.representation.Equiv A.val.obj.representation)

/-- The normalized comparison followed by inducing transport when the lift
stabilizes the class, extended by zero for all other lifts. -/
def stabilizerTerm (C : WeylSectionComparisonData.{u, uV} a ha mu d hG) (t : Theta)
    (n : C.Lift t t.1) (A : Reps t) (z : orbitFiber A.val) : orbitFiber A.val := by
  classical
  exact if h : FixesInducing C t n A then
    productInducedCoefficientTransport (decomposition t.1) (isClosed_radical t.1)
      (Classical.choice h) (C.fiberComparison t t.1 n A z)
  else 0

/-- One term per relative Weyl class, retaining just the inducing stabilizer. -/
def stabilizerSum (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)
    [Finite (relativeWeylGroup i)] (t : Theta) (lift : WeylClasses C t → C.Lift t t.1)
    (A : Reps t) (z : orbitFiber A.val) : orbitFiber A.val :=
  ∑ w ∈ @Finset.univ _ (Fintype.ofFinite (WeylClasses C t)), stabilizerTerm C t (lift w) A z

/-- A smooth section can be chosen so that the packet comparison sum at one
inducing representative reduces term by term to its stabilizer. -/
def WeylIsolationStatement : Prop :=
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
    [Finite (relativeWeylGroup i)] (t : Theta) (lift : WeylClasses C t → C.Lift t t.1),
    (RenardCartan.splitValuationImage (a t.1)).FiniteIndex →
    ∀ (A : Reps t) (z : orbitFiber A.val),
      ∃ v : Sections t, v.val A = z ∧
        (∀ w, (packetSummand C t (lift w) v t.2).val A = stabilizerTerm C t (lift w) A z) ∧
        (packetSection C t lift v t.2).val A = stabilizerSum C t lift A z

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
