import Langlands.TraceFormula.Ordinary.WeightedCharacter.SquareLine
import Langlands.Representation.Plancherel.RationalImaginaryParameters

/-! # Normalization along the exponential lines of the inducing Levi -/

noncomputable section

set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands Langlands.Plancherel

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u uV

open Aubert.General UnramifiedOperatorFamily
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open ActualConjugateLeviCoherence (LeviNormalization)

section Parameters

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (H : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]

local instance : TopologicalSpace (rationalPoints H) := rationalPointTopology F H.X

set_option quotPrecheck false in
local notation "νH" => (fun ψ => (rationalNormCharacters H ψ).toMul)

/-- Multiplication by a real scalar preserves imaginary additive parameters. -/
def scaleDirection (d : rationalImageImaginaryParameters H) (t : ℝ) :
    rationalImageImaginaryParameters H :=
  ⟨(t : ℂ) • d.val, by
    intro a
    change ((t : ℂ) * d.val a).re = 0
    simp [Complex.mul_re, d.property a]⟩

/-- At `z = t I` the exponent is `t d` for the imaginary direction `d`. -/
def complexTwist (x : unitaryUnramifiedCharacters νH)
    (d : rationalImageImaginaryParameters H) (z : ℂ) : unramifiedCharacters νH :=
  unitaryToUnramified H x * rationalCanonicalUnramifiedComplexExponential H
    (Multiplicative.ofAdd ((-Complex.I * z) • d.val))

/-- The imaginary restriction with values in the unitary unramified characters. -/
def unitaryTwist (x : unitaryUnramifiedCharacters νH)
    (d : rationalImageImaginaryParameters H) (t : ℝ) : unitaryUnramifiedCharacters νH :=
  x * rationalCanonicalImaginaryUnramifiedCharacter H (scaleDirection H d t)

end Parameters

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

namespace OppositeCompact

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G} (C : OppositeCompact χ)
  (hG : IsConnectedReductive G) (A : SmoothRep.{0, u, uV} ℂ (levi χ))
  (S : C.Data hG A) (b : InvariantPositiveForm A.representation)

local notation "L" => parameterScheme χ
local notation "Xu" => unitaryUnramifiedCharacters (normCharacters χ)
local notation "R" => unramifiedRegularFunctions (normCharacters χ)

/-- A single fraction works on a dense set of lines through each unitary twist,
with the imaginary parameters carrying their pointwise topology. -/
def OnTwists : Prop :=
  letI := rationalImageComplexParameterTopology L
  ∃ (n d : R) (B : Set Xu),
    (∀ y : Xu, d.val (unitaryToUnramified L y) ≠ 0) ∧
    algebraMap R _ n / algebraMap R _ d = S.scalar⁻¹ ∧ Dense B ∧
    ∀ x : Xu,
      Function.Surjective (fun v => unitaryTwist L x v 1) ∧
      Dense {v | unitaryTwist L x v 1 ∈ B} ∧
      ∀ v : rationalImageImaginaryParameters L,
        let τ := complexTwist L x v
        let ρ := unitaryTwist L x v
        ρ 0 = x ∧ (∀ t, τ (axis t) = unitaryToUnramified L (ρ t)) ∧
        (∀ g, AnalyticOnNhd ℂ (fun z => unramifiedEvaluation (normCharacters χ) g (τ z))
          Set.univ) ∧
        ((∃ t, ρ t ∈ B) →
          Dense (ρ ⁻¹' B) ∧
          ∃ (h₁ : ∀ t : ρ ⁻¹' B, τ (axis t) ∈ S.forward.regularRegion)
            (h₂ : ∀ t : ρ ⁻¹' B, τ (axis t) ∈ S.reverse.regularRegion),
            HasPolarOperators (fun t => C.forward hG A S b ⟨τ (axis t), h₁ t⟩)
              (fun t => C.reverse hG A S b ⟨τ (axis t), h₂ t⟩) (lineFraction τ n d))

end OppositeCompact

/-- Actual unitary twists through every base point for square-integrable data. -/
def TwistLineStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (A : SmoothRep.{0, u, uV} ℂ (levi χ)) (_D : LeviNormalization χ A),
    Nonempty (OppositeCompact χ) ∧
      ∀ C : OppositeCompact χ, Nonempty (C.Data hG A) ∧
        Nonempty (InvariantPositiveForm A.representation) ∧
        ∀ (S : C.Data hG A) (b : InvariantPositiveForm A.representation), C.OnTwists hG A S b

end Langlands.TraceFormula.Ordinary.WeightedCharacter
