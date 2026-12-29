import Langlands.TraceFormula.Ordinary.WeightedCharacter.AmbientTwist
import Langlands.Representation.Plancherel.UnramifiedAmbientTwist
import Langlands.Representation.Plancherel.ContinuedIntertwiningBaseChange

/-! # Compact restriction of the character-twist law -/

noncomputable section

set_option maxHeartbeats 500000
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

namespace AmbientTwist

private theorem compare {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (L : GroupScheme (Spec (CommRingCat.of F)))
    [TopologicalSpace (GroupScheme.rationalPoints L)]
    (hp : Continuous (rationalValuationImageProjection L)) (hL : IsConnectedReductive L)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {Ω : Set (unramifiedCharacters (fun ψ => (rationalNormCharacters L ψ).toMul))}
    {J : Ω → V →ₗ[ℂ] W} (τ : unramifiedCharacters (fun ψ => (rationalNormCharacters L ψ).toMul))
    (i : ∀ z, τ * z ∈ Ω ↔ z ∈ Ω)
    (j : ∀ z (hz : z ∈ Ω) (ht : τ * z ∈ Ω), J ⟨τ * z,ht⟩ = J ⟨z,hz⟩)
    (p q : RationalOperatorContinuationData Ω J) (D : Set (unramifiedCharacters (fun ψ => (rationalNormCharacters L ψ).toMul)))
    (hD : IsOpen D) (hne : D.Nonempty) (hsub : D ⊆ Ω)
    (z) (hz : z ∈ q.regularRegion) (ht : τ * z ∈ p.regularRegion) :
    p.continuedOperator ⟨τ * z,ht⟩ = q.continuedOperator ⟨z,hz⟩ := by
  have htrans : D ⊆ (unramifiedParameterTranslation _ τ) ⁻¹' Ω :=
    fun y hy => (i y).mpr (hsub hy)
  have heq := rationalOperatorContinuationData_translation_natural L hp hL
    τ p q LinearMap.id LinearMap.id hD hne htrans hsub
    (fun y hy => by
      rw [LinearMap.comp_id, LinearMap.id_comp]
      exact (j y (hsub hy) (htrans hy)).symm) ⟨z,ht,hz⟩
  rw [LinearMap.comp_id, LinearMap.id_comp] at heq
  exact heq.symm

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (hG : IsConnectedReductive G)
    (K : OpenSubgroup (RationalPoint F G.X))
    (hK : IsCompact (K : Set (RationalPoint F G.X)))
    (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
    (hψK : ∀ g : RationalPoint F G.X,
      ∃ p : parabolic ψ, ∃ k : K, g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hψ' : Dynamic.centralizer ψ' = Dynamic.centralizer χ)
    (hψ'K : ∀ g : RationalPoint F G.X,
      ∃ p : parabolic ψ', ∃ k : K, g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
    (hδ : SquaredModulusCompatibility (commonDecomposition χ ψ hψ) (radical_isClosed ψ)
      (commonDecomposition χ ψ' hψ') (radical_isClosed ψ'))
    (A : SmoothRep.{0, u, uV} ℂ (levi χ))
    (τ : unramifiedCharacters (normCharacters χ))
    (eta : Induction.SmoothCharacter ℂ (RationalPoint F G.X))
    (hU : radical ψ ≤ eta.toMonoidHom.ker) (hU' : radical ψ' ≤ eta.toMonoidHom.ker)
    (htriv : K.toSubgroup ≤ eta.toMonoidHom.ker)
    (htau : ∀ m : levi χ, (parameterTransport χ τ).val m = eta.toMonoidHom m.val)

local notation "Ω" => pairFullDomainRegion χ K hK ψ hψ ψ' A
local notation "J" => compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ A
local notation "h₀" => commonDecomposition χ ψ hψ
local notation "qν" => pairQuotientMeasure K hK ψ ψ'

include hU hU' htau in
private theorem domain_iff (z) : τ * z ∈ Ω ↔ z ∈ Ω := by
  have he := domain_eq_top_ambientParameter_iff h₀ (radical_isClosed ψ) (leviNormCharacters χ)
    eta hU (parameterTransport χ τ) (fun m => (htau m).symm) A (parameterTransport χ z)
    (radical ψ') hU' qν
  rw [← map_mul (parameterTransport χ) τ z] at he
  exact he

include hU hU' htriv htau in
private theorem hop (z) (hz : z ∈ Ω) (ht : τ * z ∈ Ω) : J ⟨τ * z,ht⟩ = J ⟨z,hz⟩ := by
  have he := standardCompactOperator_ambientParameter h₀ (radical_isClosed ψ)
    (leviNormCharacters χ) eta hU (parameterTransport χ τ) (fun m => (htau m).symm)
    A (parameterTransport χ z) (radical ψ') hU' qν
    (commonDecomposition χ ψ' hψ') (radical_isClosed ψ') (radicalHaar ψ' K hK)
    (pairIntersectionHaar K hK ψ ψ') (pairQuotientMeasure_isCompatible K hK ψ ψ')
    (levi_isClosed χ) hδ (radical_unimodular ψ hG) (radical_unimodular ψ' hG)
    K (parabolic_isClosed ψ) (parabolic_isClosed ψ') hK hψK hψ'K
    (fun a => (normCharacters_continuous χ a).comp (parameterHomeomorph χ).symm.continuous)
    (commonProjection_continuous χ ψ hψ) (commonProjection_continuous χ ψ' hψ') htriv hz
    (by
      change domain h₀ (radical_isClosed ψ) (radical ψ')
        (A.twist (parameterTransport χ (τ * z)).val.toMonoidHom
          (unramifiedCharacter_isOpen_ker (leviNormCharacters χ)
            (parameterTransport χ (τ * z)))) qν = ⊤ at ht
      rw [map_mul (parameterTransport χ) τ z] at ht
      exact ht)
  simp only [← map_mul (parameterTransport χ) τ z] at he
  exact he

end AmbientTwist

theorem ambientTwist : AmbientTwistStatement.{u,uV} := by
  intro F _ _ _ _ G _ _ χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ A τ eta hU hU' htriv htau
  have i := AmbientTwist.domain_iff χ K hK ψ hψ ψ' A τ eta hU hU' htau
  have j := AmbientTwist.hop χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ A τ eta hU hU' htriv htau
  exact ⟨i, j, AmbientTwist.compare (parameterScheme χ) (parameterProjection_continuous χ)
    (parameterScheme_isConnectedReductive χ hG) (J := compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K
      hδ A) τ i j⟩

end Langlands.TraceFormula.Ordinary.WeightedCharacter
