import Langlands.TraceFormula.Ordinary.WeightedCharacter.PolarOperators
import Langlands.Representation.Plancherel.DynamicCommonLeviPairPoleData

/-! # Normalization on lines for opposite compact standard operators -/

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

/-- Opposite compact integral continuations on a common Levi with the
spectral and measure hypotheses of the common pole clearing theorem. -/
structure StandardPair {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] where
  χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G
  hG : IsConnectedReductive G
  K : OpenSubgroup (RationalPoint F G.X)
  hK : IsCompact (K : Set (RationalPoint F G.X))
  ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G
  hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ
  hψK : ∀ g : RationalPoint F G.X,
    ∃ p : parabolic ψ, ∃ k : K, g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X)
  ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G
  hψ' : Dynamic.centralizer ψ' = Dynamic.centralizer χ
  hψ'K : ∀ g : RationalPoint F G.X,
    ∃ p : parabolic ψ', ∃ k : K, g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X)
  hδ : SquaredModulusCompatibility (commonDecomposition χ ψ hψ) (radical_isClosed ψ)
    (commonDecomposition χ ψ' hψ') (radical_isClosed ψ')
  hδ' : SquaredModulusCompatibility (commonDecomposition χ ψ' hψ') (radical_isClosed ψ')
    (commonDecomposition χ ψ hψ) (radical_isClosed ψ)
  hbot : radical ψ ⊓ radical ψ' = ⊥
  hrec : ∀ m : levi χ,
    HaarModulus.closedRestrictCharacter (radical ψ) (radical_isClosed ψ) (levi χ)
        (commonDecomposition χ ψ hψ).levi_le_normalizer m *
      HaarModulus.closedRestrictCharacter (radical ψ') (radical_isClosed ψ') (levi χ)
        (commonDecomposition χ ψ' hψ').levi_le_normalizer m = 1
  hKsplit : ∀ p : parabolic ψ, (p : RationalPoint F G.X) ∈ K →
    ((commonDecomposition χ ψ hψ).projection p : RationalPoint F G.X) ∈ K
  hK'split : ∀ p : parabolic ψ', (p : RationalPoint F G.X) ∈ K →
    ((commonDecomposition χ ψ' hψ').projection p : RationalPoint F G.X) ∈ K
  Y : SmoothRep.{0, u, uV} ℂ (levi χ)
  hirr : Y.IsIrreducible
  hadm : Y.IsAdmissible
  bY : InvariantPositiveForm Y.representation
  p₁ : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ hψ ψ' Y)
    (compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ Y)
  p₂ : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ' hψ' ψ Y)
    (compactFamily χ hG K hK ψ' hψ' hψ'K ψ hψ hψK hδ' Y)
  D₁ : Set (unramifiedCharacters (normCharacters χ))
  D₂ : Set (unramifiedCharacters (normCharacters χ))
  hD₁ : IsOpen D₁
  hne₁ : D₁.Nonempty
  hD₁Ω : D₁ ⊆ pairFullDomainRegion χ K hK ψ hψ ψ' Y
  hD₂ : IsOpen D₂
  hne₂ : D₂.Nonempty
  hD₂Ω : D₂ ⊆ pairFullDomainRegion χ K hK ψ' hψ' ψ Y
  E : Set (unramifiedCharacters (normCharacters χ))
  hE : IsOpen E
  hneE : E.Nonempty
  hE₁ : E ⊆ p₁.regularRegion
  hE₂ : E ⊆ p₂.regularRegion
  hscalar : ∀ y (hy : y ∈ E), ∃ c : ℂ,
    (p₂.continuedOperator ⟨y, hE₂ hy⟩).comp (p₁.continuedOperator ⟨y, hE₁ hy⟩) =
        c • LinearMap.id ∧
      (p₁.continuedOperator ⟨y, hE₁ hy⟩).comp (p₂.continuedOperator ⟨y, hE₂ hy⟩) =
        c • LinearMap.id
  v : CompactInductionPicture (commonDecomposition χ ψ hψ) K Y
  ℓ : CompactInductionPicture (commonDecomposition χ ψ hψ) K Y →ₗ[ℂ] ℂ
  hℓ : ℓ v = 1
  v' : CompactInductionPicture (commonDecomposition χ ψ' hψ') K Y
  ℓ' : CompactInductionPicture (commonDecomposition χ ψ' hψ') K Y →ₗ[ℂ] ℂ
  hℓ' : ℓ' v' = 1
  hS : continuedCompositeRationalScalar (parameterScheme χ) (parameterProjection_continuous χ)
    (parameterScheme_isConnectedReductive χ hG) p₁ p₂ (hne₁.mono hD₁Ω) (hne₂.mono hD₂Ω)
      v ℓ ≠ 0
  hreg : RationalFunctionUnitaryRegular (parameterScheme χ)
    (parameterScheme_isConnectedReductive χ hG)
    (continuedCompositeRationalScalar (parameterScheme χ) (parameterProjection_continuous χ)
      (parameterScheme_isConnectedReductive χ hG) p₁ p₂ (hne₁.mono hD₁Ω) (hne₂.mono hD₂Ω)
        v ℓ)⁻¹

namespace StandardPair

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (P : StandardPair.{u,uV} G)

local notation "X" => unramifiedCharacters (normCharacters P.χ)
local notation "Xu" => unitaryUnramifiedCharacters (normCharacters P.χ)
local notation "R" => unramifiedRegularFunctions (normCharacters P.χ)
local notation "L" => parameterScheme P.χ
local notation "e₀" => toNormed (commonDecomposition P.χ P.ψ P.hψ) P.K P.hK P.Y P.bY
local notation "e₁" => toNormed (commonDecomposition P.χ P.ψ' P.hψ') P.K P.hK P.Y P.bY

/-- Forward continued compact operator in the norm of the compact pairing. -/
def forward (z : P.p₁.regularRegion) :=
  (e₁).toLinearMap.comp ((P.p₁.continuedOperator z).comp (e₀).symm.toLinearMap)

/-- Reverse continued compact operator in the norm of the compact pairing. -/
def reverse (z : P.p₂.regularRegion) :=
  (e₀).toLinearMap.comp ((P.p₂.continuedOperator z).comp (e₁).symm.toLinearMap)

/-- Inverse round-trip scalar in the rational function field. -/
def inverseScalar :=
  (continuedCompositeRationalScalar L (parameterProjection_continuous P.χ)
    (parameterScheme_isConnectedReductive P.χ P.hG) P.p₁ P.p₂
    (P.hne₁.mono P.hD₁Ω) (P.hne₂.mono P.hD₂Ω) P.v P.ℓ)⁻¹

/-- One regular scalar fraction and a dense unitary locus that work
simultaneously for all analytic lines meeting that locus. -/
def Normalizable : Prop :=
  ∃ (n d : R) (B : Set Xu),
    (∀ y : Xu, d.val (unitaryToUnramified L y) ≠ 0) ∧
    algebraMap R _ n / algebraMap R _ d = P.inverseScalar ∧ Dense B ∧
    ∀ (τ : ℂ → X) (ρ : ℝ → Xu),
      (∀ g, AnalyticOnNhd ℂ (fun z => unramifiedEvaluation (normCharacters P.χ) g (τ z))
        Set.univ) →
      (∀ t, τ (axis t) = unitaryToUnramified L (ρ t)) → (∃ t, ρ t ∈ B) →
      Dense (ρ ⁻¹' B) ∧
      ∃ (h₁ : ∀ t : ρ ⁻¹' B, τ (axis t) ∈ P.p₁.regularRegion)
        (h₂ : ∀ t : ρ ⁻¹' B, τ (axis t) ∈ P.p₂.regularRegion),
        HasPolarOperators (fun t => P.forward ⟨τ (axis t), h₁ t⟩)
          (fun t => P.reverse ⟨τ (axis t), h₂ t⟩) (lineFraction τ n d)

end StandardPair

/-- Analytic unitary normalization on lines for actual compact standard operators. -/
def StandardLineStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (P : StandardPair.{u,uV} G),
      P.Normalizable

end Langlands.TraceFormula.Ordinary.WeightedCharacter
