import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylStabilizerTensor

/-! # Unitary operators on the semistandard normalized induction -/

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

open Langlands.AlgebraicGeometry.PointTopology

/-- The smooth representation underlying a semistandard Fourier coefficient fiber. -/
abbrev fiberInduction (t : Theta) (A : Reps t) :=
  (normalizedInductionFunctor (decomposition t.1) (isClosed_radical t.1)).obj A.val.obj

/-- The compact probability form on the actual normalized induction. -/
def fiberInductionForm (hG : IsConnectedReductive G)
    (d : ∀ p : SemistandardSpectralIndex i, CompactData p)
    (hdelta : ∀ p : SemistandardSpectralIndex i, ModularNormalization p)
    (t : Theta) (A : Reps t) (b : InvariantPositiveForm A.val.obj.representation) :
    InvariantPositiveForm (fiberInduction t A).representation :=
  letI : LocallyCompactSpace (parabolic t.1) := (isClosed_parabolic t.1).locallyCompactSpace
  CompactInduction.invariantPositiveForm (decomposition t.1) (isClosed_radical t.1)
    (isClosed_parabolic t.1) (d t.1).compact (d t.1).isCompact (d t.1).factorization_mem
    (fun g => RationalPointFamily.rationalReductiveUnimodularity F G hG standardCocharacter g)
    (hdelta t.1) A.val.obj b

/-- The tensor coordinates of the Fourier transform at this inducing representative. -/
abbrev fiberTensors (hG : IsConnectedReductive G)
    (d : ∀ p : SemistandardSpectralIndex i, CompactData p)
    (hdelta : ∀ p : SemistandardSpectralIndex i, ModularNormalization p)
    (t : Theta) (A : Reps t) :=
  rationalSemistandardFourierTensorEquiv hG t.1 (d t.1) (hdelta t.1) A.val.obj
    _ _ (mu t.1) (rationalSemistandardFourierRepresentative_isSquareIntegrable a ha mu t A)

/-- A lift stabilizing the inducing representation acts in Fourier coordinates
by a unitary self-intertwiner and its inverse pullback on the smooth dual. -/
def WeylStabilizerUnitaryStatement : Prop :=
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
    ∀ (t : Theta) (A : Reps t),
      let E := fiberInduction t A
      let e := fiberTensors hG d hdelta t A
      Nontrivial E ∧ IsUnitarizable A.val.obj.representation ∧
      ∀ (b : InvariantPositiveForm A.val.obj.representation) (n : C.Lift t t.1),
        FixesInducing C t n A →
        let B := fiberInductionForm hG d hdelta t A b
        ∃ U : E.representation.Equiv E.representation,
          (∀ x y, B.inner (U x) (U y) = B.inner x y) ∧
          (∀ z, e (stabilizerTerm C t n A z) = coefficientTensorCongr (A := E) (B := E) U (e z)) ∧
          (∀ v y x : E, coefficientTensorToEnd E (e (stabilizerTerm C t n A
            (e.symm (v ⊗ₜ[ℂ] B.toSmoothDual E.isSmooth y)))) x = B.inner (U y) x • U v) ∧
          ∀ V : E.representation.Equiv E.representation,
            (∀ z, e (stabilizerTerm C t n A z) = coefficientTensorCongr (A := E) (B := E) V (e z)) →
            ∃ c : ℂˣ, ∀ x, U x = (c : ℂ) • V x

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
