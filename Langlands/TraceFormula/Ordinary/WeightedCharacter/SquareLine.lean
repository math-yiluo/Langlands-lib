import Langlands.TraceFormula.Ordinary.WeightedCharacter.StandardLine
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceDensityTransportReduction
import Langlands.Representation.Plancherel.ActualConjugateLeviCoherenceStatement
import Langlands.GroupScheme.Rational.RootReflectionExistenceProof
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof

/-! # Unitary axis normalization for square-integrable inducing data -/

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

open ActualConjugateLeviCoherence (LeviNormalization)

/-- The compact subgroup is in Iwasawa position and its intersections with the
opposite parabolics are preserved by the two Levi projections. -/
structure OppositeCompact {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) where
  K : OpenSubgroup (RationalPoint F G.X)
  hK : IsCompact (K : Set (RationalPoint F G.X))
  hPK : ∀ g : RationalPoint F G.X,
    ∃ p : parabolic χ, ∃ k : K, g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X)
  hOppK : ∀ g : RationalPoint F G.X,
    ∃ p : oppositeParabolic χ, ∃ k : K, g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X)
  split : ∀ p : parabolic χ, (p : RationalPoint F G.X) ∈ K →
    ((decomposition χ).projection p : RationalPoint F G.X) ∈ K
  splitOpp : ∀ p : oppositeParabolic χ, (p : RationalPoint F G.X) ∈ K →
    ((oppositeDecomposition χ).projection p : RationalPoint F G.X) ∈ K

namespace OppositeCompact

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G} (C : OppositeCompact χ)
  (hG : IsConnectedReductive G) (A : SmoothRep.{0, u, uV} ℂ (levi χ))

/-- Genuine continuations of the opposite compact standard integrals and
a generic irreducibility domain for the inducing representation. -/
abbrev Data := OppositeScalarData χ relativeRootReflectionExistence centralSplitTorusCharacter
  hG C.K C.hK C.hPK C.hOppK A

variable (S : C.Data hG A) (b : InvariantPositiveForm A.representation)

local notation "e₀" => toNormed (decomposition χ) C.K C.hK A b
local notation "e₁" => toNormed (oppositeDecomposition χ) C.K C.hK A b

/-- Forward continuation with the norm of the specified invariant form. -/
def forward (z : S.forward.regularRegion) :=
  (e₁).toLinearMap.comp ((S.forward.continuedOperator z).comp (e₀).symm.toLinearMap)

/-- Reverse continuation with the same choice of form and compact subgroup. -/
def reverse (z : S.reverse.regularRegion) :=
  (e₀).toLinearMap.comp ((S.reverse.continuedOperator z).comp (e₁).symm.toLinearMap)

local notation "X" => unramifiedCharacters (normCharacters χ)
local notation "Xu" => unitaryUnramifiedCharacters (normCharacters χ)
local notation "R" => unramifiedRegularFunctions (normCharacters χ)
local notation "L" => parameterScheme χ

/-- A fraction for the inverse of the canonical opposite scalar, with analytic
normalization in both directions on every line meeting one dense unitary set. -/
def Normalizable : Prop :=
  ∃ (n d : R) (B : Set Xu),
    (∀ y : Xu, d.val (unitaryToUnramified L y) ≠ 0) ∧
    algebraMap R _ n / algebraMap R _ d = S.scalar⁻¹ ∧ Dense B ∧
    ∀ (τ : ℂ → X) (ρ : ℝ → Xu),
      (∀ g, AnalyticOnNhd ℂ (fun z => unramifiedEvaluation (normCharacters χ) g (τ z))
        Set.univ) →
      (∀ t, τ (axis t) = unitaryToUnramified L (ρ t)) → (∃ t, ρ t ∈ B) →
      Dense (ρ ⁻¹' B) ∧
      ∃ (h₁ : ∀ t : ρ ⁻¹' B, τ (axis t) ∈ S.forward.regularRegion)
        (h₂ : ∀ t : ρ ⁻¹' B, τ (axis t) ∈ S.reverse.regularRegion),
        HasPolarOperators (fun t => C.forward hG A S b ⟨τ (axis t), h₁ t⟩)
          (fun t => C.reverse hG A S b ⟨τ (axis t), h₂ t⟩) (lineFraction τ n d)

end OppositeCompact

/-- Every square-integrable irreducible inducing object has opposite integral
data, and every such choice admits the canonical inverse scalar on lines. -/
def SquareLineStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (C : OppositeCompact χ)
    (A : SmoothRep.{0, u, uV} ℂ (levi χ)) (_D : LeviNormalization χ A),
    Nonempty (C.Data hG A) ∧ Nonempty (InvariantPositiveForm A.representation) ∧
      ∀ (S : C.Data hG A) (b : InvariantPositiveForm A.representation), C.Normalizable hG A S b

end Langlands.TraceFormula.Ordinary.WeightedCharacter
