import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylIntrinsicTensor
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylIsolation
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierCovariance

/-! # The action of one inducing stabilizer element on Fourier tensors -/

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

/-- The comparison and return to the original inducing representative as a
self-equivalence of the product representation. -/
def stabilizerEquiv (C : WeylSectionComparisonData.{u, uV} a ha mu d hG) (t : Theta)
    (n : C.Lift t t.1) (A : Reps t) (h : FixesInducing C t n A) :
    (orbitFiber A.val).representation.Equiv (orbitFiber A.val).representation :=
  (C.fiberComparisonEquiv t t.1 n A).trans
    (productInducedCoefficientTransport (decomposition t.1) (isClosed_radical t.1)
      (Classical.choice h))

/-- The comparison for a stabilizing lift preserves the coefficient and the product form,
and factors in the tensor coordinates of the actual Fourier transform. -/
def WeylStabilizerTensorStatement : Prop :=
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
    [∀ p, (mu p).IsInvInvariant]
    (hdelta : ∀ p : SemistandardSpectralIndex i, ModularNormalization p),
    SourceMeasure.IntrinsicQuotientNormalization a mu d →
    ∀ (t : Theta) (n : C.Lift t t.1) (A : Reps t) (h : FixesInducing C t n A),
      letI : Nonempty (CompactOpenSubgroup (rationalPoints G)) :=
        ⟨⟨(d t.1).compact, (d t.1).isCompact⟩⟩
      letI : LocallyCompactSpace (parabolic t.1) := (isClosed_parabolic t.1).locallyCompactSpace
      let U := stabilizerEquiv C t n A h
      let e := rationalSemistandardFourierTensorEquiv hG t.1 (d t.1) (hdelta t.1) A.val.obj
        _ _ (mu t.1) (rationalSemistandardFourierRepresentative_isSquareIntegrable a ha mu t A)
      let E := rationalSemistandardFourierFiberCoefficient hG a ha mu d hdelta t A
      let b := rationalSemistandardFourierFiberForm hG a ha mu d hdelta t A
      (∀ z, stabilizerTerm C t n A z = U z) ∧
      MapsTensorFactors e.symm.toLinearEquiv e.symm.toLinearEquiv U.toLinearMap ∧
      (∀ z, E (U z) = E z) ∧ (∀ z w, b.inner (U z) (U w) = b.inner z w)

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
