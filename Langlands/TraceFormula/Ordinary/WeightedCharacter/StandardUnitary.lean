import Langlands.TraceFormula.Ordinary.WeightedCharacter.StandardLine
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RegularUnitaryPair
import Langlands.TraceFormula.Ordinary.WeightedCharacter.BalancedUnitary

/-! # A single normalization for standard operators over the unitary torus -/

noncomputable section

set_option maxHeartbeats 6400000
set_option maxRecDepth 4096

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands Langlands.Plancherel

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u uV

open Aubert.General Induction StandardIntertwining UnramifiedOperatorFamily Haar
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open OppositeIntertwiningHermitianAdjunction OppositeIntertwiningDualAdjunction
open DynamicOppositeHermitianAdjunctionProof DynamicOppositeDualAdjunctionProof
open DynamicOppositeContragredientDomain DynamicCommonLeviComposition DynamicCommonLeviCompact
open DynamicCommonLeviPairDual DynamicCommonLeviPairNormIdentity DynamicCommonLeviPairPoleClearing
open DynamicCommonLeviContinuation

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2
  Langlands.Plancherel.hermitianAdjunctionPointMeasurable
  Langlands.Plancherel.hermitianAdjunctionPointBorel
open DynamicCommonLeviPairPoleData
attribute [local instance] pairDataLeviMeasurable pairDataLeviBorel pairDataLeviLocallyCompact
  pairDataLeviSecondCountable pairDataRadicalMeasurable pairDataRadicalBorel
  pairDataRadicalLocallyCompact pairDataRadicalSecondCountable pairDataIntersectionMeasurable
  pairDataIntersectionBorel pairDataQuotientMeasurable pairDataQuotientBorel

universe t v w

/-- A regular quotient on the unitary locus agreeing with the cleared
compact operator at every point of its original regular region. -/
def ClearedFamily {H : Type*} [Group H] [TopologicalSpace H] {κ : Type*}
    {ν : κ → (H →* ℝ≥0ˣ)} {Y : Type*} (χ : Y → unramifiedCharacters ν)
    (q : unramifiedRegularFunctions ν)
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {W : Type w} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {Ω : Set (unramifiedCharacters ν)} (J : Ω → V →ₗ[ℂ] W) (A : Y → V →ₗ[ℂ] W) : Prop :=
  OperatorQuotient χ (fun _ => True) A ∧
    ∀ y (hy : χ y ∈ Ω), A y = q.val (χ y) • J ⟨χ y, hy⟩

/-- One normalized family for all parameters, with real analytic columns
in every chart where the character evaluations are real analytic. -/
def TorusNormalization {H : Type*} [Group H] [TopologicalSpace H] {κ : Type*}
    {ν : κ → (H →* ℝ≥0ˣ)} {Y : Type*} [TopologicalSpace Y]
    (χ : Y → unramifiedCharacters ν)
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {W : Type w} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {Ω Ω' : Set (unramifiedCharacters ν)} (J : Ω → V →ₗ[ℂ] W) (J' : Ω' → W →ₗ[ℂ] V)
    (q m d : unramifiedRegularFunctions ν) : Prop :=
  let σ := fun y => m.val (χ y) / d.val (χ y)
  let weight := fun y => q.val (χ y) ^ 2 * σ y
  (∀ y, d.val (χ y) ≠ 0 ∧ m.val (χ y) ≠ 0 ∧ weight y = (‖weight y‖ : ℂ)) ∧
  Dense {y | χ y ∈ Ω ∧ χ y ∈ Ω' ∧ q.val (χ y) ≠ 0} ∧
  ∃ (A : Y → V →ₗ[ℂ] W) (B : Y → W →ₗ[ℂ] V) (U : Y → V ≃ₗᵢ[ℂ] W),
    ClearedFamily χ q J A ∧ ClearedFamily χ q J' B ∧
    BalancedUnitary.{_,v,w,t} σ A B U ∧
    ∀ {E : Type t} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → Y) (z : E),
      (∀ g, AnalyticAt ℝ (fun x => unramifiedEvaluation ν g (χ (f x))) z) →
      AnalyticAt ℝ (fun x => polarPhase (σ (f x))) z ∧
      (∀ a, AnalyticAt ℝ (fun x => U (f x) a) z) ∧
      (∀ b, AnalyticAt ℝ (fun x => (U (f x)).symm b) z)

namespace StandardPair

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (P : StandardPair.{u,uV} G)

local notation "R" => unramifiedRegularFunctions (normCharacters P.χ)
local notation "L" => parameterScheme P.χ

/-- The inverse round-trip scalar has a square pole product times a
unit on the unitary torus, with both operators normalized using that unit. -/
def GlobalNormalization : Prop :=
  ∃ (qs : List (RationalUnitaryBasisPole L)) (m d : R),
    let q := rationalUnitaryPoleProduct L qs
    algebraMap R _ (q ^ 2 * m) / algebraMap R _ d = P.inverseScalar ∧
    TorusNormalization.{t} (unitaryToUnramified L) P.forward P.reverse q m d

end StandardPair

/-- Global real analytic normalization for opposite compact standard operators. -/
def StandardUnitaryStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (P : StandardPair.{u,uV} G),
      StandardPair.GlobalNormalization.{u,uV,t} P

end Langlands.TraceFormula.Ordinary.WeightedCharacter
