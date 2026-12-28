import Langlands.TraceFormula.Ordinary.WeightedCharacter.CommonRegular
import Langlands.Representation.Plancherel.RationalRankOneOperatorDenominator

/-! # Simultaneous pole clearing for two parabolics with common Levi -/
noncomputable section

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands Langlands.Plancherel

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

open Aubert.General Induction Aubert.General.RepresentedParabolic
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open DynamicCommonLeviComposition DynamicCommonLeviContinuation
open DynamicCommonLeviCompact DynamicCommonLeviStructuralComparison
open ActualCommonLeviTensor UnramifiedOperatorFamily StandardIntertwining
open DynamicCommonLeviPresentations

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel
  ActualCommonLeviV3.ambientMeasurable ActualCommonLeviV3.ambientBorel

open ActualCommonLeviV3

open ActualConjugateLeviCoherence (LeviNormalization)

open ValuationKernelCoordinates

section

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (H : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]

local instance commonClearingTopology : TopologicalSpace (rationalPoints H) :=
  rationalPointTopology F H.X

set_option quotPrecheck false in
local notation "ν" => fun a => (rationalNormCharacters H a).toMul
local notation "X" => unramifiedCharacters ν
local notation "U" => unitaryUnramifiedCharacters ν
local notation "R" => unramifiedRegularFunctions ν

/-- A common factor clearing both operator fractions, whose square divides the
numerator of the reciprocal scalar in a presentation regular on the unitary torus. -/
def HasCommonClearing {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (r : R) (P : X → V →ₗ[ℂ] W) (s : R) (S : X → W →ₗ[ℂ] V) (a b : R) : Prop :=
  ∃ (n d : R) (p : RationalOperatorPolePresentation H r P)
    (q : RationalOperatorPolePresentation H s S)
    (qs : List (RationalUnitaryBasisPole H)) (N : X → V →ₗ[ℂ] W) (M : X → W →ₗ[ℂ] V),
    let Q := rationalUnitaryPoleProduct H qs
    let u := unitaryToUnramified H
    n * a = d * b ∧ (∀ y : U, d.val (u y) ≠ 0) ∧ Q ^ 2 ∣ n ∧
    IsPolynomialOperatorOn Set.univ (fun z => N z.val) ∧
    IsPolynomialOperatorOn Set.univ (fun z => M z.val) ∧
    (∀ z, p.factors.remainder.val z • Q.val z • p.numerator z = p.denominator.val z • N z) ∧
    (∀ z, q.factors.remainder.val z • Q.val z • q.numerator z = q.denominator.val z • M z) ∧
    Dense {y : U | n.val (u y) ≠ 0 ∧ r.val (u y) ≠ 0 ∧ s.val (u y) ≠ 0 ∧
      p.denominator.val (u y) ≠ 0 ∧ q.denominator.val (u y) ≠ 0} ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : U, ‖Q.val (u y)‖ ^ 2 * ‖d.val (u y)‖ ≤ C * ‖n.val (u y)‖

end

/-- Clear both continued operators for any two parabolics with the same Levi
and the same rational scalar in the two orders. -/
def CommonClearingStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G}
    (hG : IsConnectedReductive G)
    (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
    (x y : GalleryVertex χ)
    (hxK : ∀ g : rationalPoints G, ∃ p : parabolic x.val, ∃ k : K, g = (p : rationalPoints G) * k)
    (hyK : ∀ g : rationalPoints G, ∃ p : parabolic y.val, ∃ k : K, g = (p : rationalPoints G) * k)
    (A : SmoothRep.{0, u, uV} ℂ (levi χ))
    (_D : LeviNormalization χ A) (_b : InvariantPositiveForm A.representation)
    (p : ContinuedPair χ hG K hK x.val x.property hxK y.val y.property hyK A)
    (q : ContinuedPair χ hG K hK y.val y.property hyK x.val x.property hxK A),
    let L := parameterScheme χ
    let R := unramifiedRegularFunctions (normCharacters χ)
    let V := CompactInductionPicture (commonDecomposition χ x.val x.property) K A
    let W := CompactInductionPicture (commonDecomposition χ y.val y.property) K A
    ∀ a b : R, a ≠ 0 → b ≠ 0 →
    (∀ z : ↥(p.regularRegion ∩ q.regularRegion), b.val z.val ≠ 0 ∧
      p.presentation.continuedComposite q.presentation z =
        (a.val z.val / b.val z.val) • (LinearMap.id : Module.End ℂ V) ∧
      q.presentation.continuedComposite p.presentation ⟨z.val, z.property.2, z.property.1⟩ =
        (a.val z.val / b.val z.val) • (LinearMap.id : Module.End ℂ W)) →
    HasCommonClearing L p.presentation.denominator p.presentation.numerator
      q.presentation.denominator q.presentation.numerator a b


end Langlands.TraceFormula.Ordinary.WeightedCharacter
