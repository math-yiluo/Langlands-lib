import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylTranslatedTensor
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylTensorProof
import Langlands.Representation.Plancherel.TranslatedStandardTensorFormula

/-! # Transport of the two tensor factors by a translated comparison -/

noncomputable section

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types true
set_option maxRecDepth 4096

universe u uV uW

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

open Langlands.Plancherel Langlands.Aubert.General Langlands.Induction
open ActualCommonLeviCoherence

open StandardIntertwining DynamicOppositeStandardIntertwining
open DynamicCommonLeviComposition DynamicCommonLeviCompact DynamicCommonLeviContinuation
open ActualCommonLeviTensor ActualCommonLeviCompactTensor ActualCommonLeviRationalTensor
open ActualCommonLeviV3 (unitaryParameter)
open ActualConjugateLeviCoherence ActualParabolicTranslation ActualParabolicUnitaryTranslation
open ActualConjugateLeviV3 (unitaryConjugateParameter)

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel

set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => (χ ≫ (G.innerIso (g : RationalPoint F G.X)).hom)
set_option hygiene false in
local notation "Ag" => conjugateRepresentation χ (g : RationalPoint F G.X) A

open TranslatedStandardTensor ActualConjugateLeviTensor

section TranslationLaw

variable {H : Type u} [Group H] [TopologicalSpace H]
  [LocallyCompactSpace H] [NonarchimedeanGroup H] [SecondCountableTopology H]
  {P M U P' M' U' : Subgroup H}
  (h : IsSemidirectDecomposition P M U) (k : IsSemidirectDecomposition P' M' U')
  (g : H) (hP : ∀ x : H, x ∈ P' ↔ g⁻¹ * x * g ∈ P)
  (hM : ∀ x : H, x ∈ M' ↔ g⁻¹ * x * g ∈ M)
  (hU' : ∀ x : H, x ∈ U' ↔ g⁻¹ * x * g ∈ U)
  (hc : IsClosed (U : Set H)) (hc' : IsClosed (U' : Set H))
  (hδ : IsUnimodularModulus U hc) (hδ' : IsUnimodularModulus U' hc')
  (A : SmoothRep.{0, u, uV} ℂ M) (B : SmoothRep.{0, u, uW} ℂ M')
  (e : ((conjugationFunctor g hM).obj A).representation.Equiv B.representation)
  [CompactSpace (Induction.LeftQuotient P)] [CompactSpace (Induction.LeftQuotient P')]

/-- The translation and conjugate inducing transport split into their
actual vector and smooth dual equivalences. -/
theorem translation_factors
    (S : (Induction.BinaryTensor.external
        ((DynamicNormalization.leviTwistedInductionFunctor h hc).obj A).representation
        ((DynamicNormalization.leviTwistedInductionFunctor h hc).obj A.contragredient).representation).Equiv
      (leviProductInducedCoefficientObject h hc A).representation)
    (T : (Induction.BinaryTensor.external
        ((DynamicNormalization.leviTwistedInductionFunctor k hc').obj B).representation
        ((DynamicNormalization.leviTwistedInductionFunctor k hc').obj B.contragredient).representation).Equiv
      (leviProductInducedCoefficientObject k hc' B).representation)
    (U₀ : (leviProductInducedCoefficientObject h hc A).representation.Equiv
      (leviProductInducedCoefficientObject k hc' B).representation)
    (hS : S = leviNormalizedProductInductionTensorEquiv h h hc hc hδ hδ A A.contragredient)
    (hT : T = leviNormalizedProductInductionTensorEquiv k k hc' hc' hδ' hδ' B B.contragredient)
    (hU₀ : U₀ = (CoefficientConjugation.leviCoefficientLeftTranslation h k g hP hM hU'
        hc hc' hδ hδ' A).trans (coefficientCongr k hc' hδ' e)) :
    MapsTensorFactors S.toLinearEquiv T.toLinearEquiv (fun v => U₀.toIntertwiningMap v) := by
  subst S T U₀
  refine ⟨(vectorFactor h k g hP hM hU' hc hc' hδ hδ' A B e).toLinearEquiv.toLinearMap,
    (dualFactor h k g hP hM hU' hc hc' hδ hδ' A B e).toLinearEquiv.toLinearMap, fun v w => ?_⟩
  simp only [Representation.Equiv.toLinearEquiv_apply, Representation.Equiv.coe_toIntertwiningMap,
    Representation.Equiv.trans_apply]
  rw [CoefficientConjugation.leviCoefficientLeftTranslation_tmul, coefficientCongr_tmul]
  rfl

end TranslationLaw

attribute [local instance] LeviNormalization.normal LeviNormalization.quotientMeasurable
  LeviNormalization.quotientBorel LeviNormalization.quotientHaar LeviNormalization.quotientInversion

set_option hygiene false in
local notation "Ps" => conjugatePresentation χ s K K hKK P
set_option hygiene false in
local notation "χs" => (χ ≫ (G.innerIso s).hom)
set_option hygiene false in
local notation "As" => conjugateRepresentation χ s A
set_option hygiene false in
local notation "zs" => unitaryConjugateParameter χ s z

private theorem unitaryTranslation_factors :
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hG : IsConnectedReductive G) (A : SmoothRep.{0, u, uV} ℂ (levi χ))
    (K : OpenSubgroup (RationalPoint F G.X)) (hK : IsCompact (K : Set (RationalPoint F G.X)))
    (s : RationalPoint F G.X) (hKK : RationalDynamicSource.conjugateCompact s K = K)
    (P : ParabolicPresentation χ K)
    (z : unitaryUnramifiedCharacters (normCharacters χ)),
    MapsTensorFactors
      (tensorEquiv χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa A
        (unitaryParameter χ z)).toLinearEquiv
      (tensorEquiv χs hG K hK (Ps).cocharacter (Ps).centralizer_eq (Ps).iwasawa As
        (unitaryParameter χs zs)).toLinearEquiv
      (fun v => (unitaryTranslation χ s A K K hKK P hG hK hK z).toIntertwiningMap v) := by
    intro F _ _ _ _ G _ _ χ hG A K hK s hKK P z
    let := quotientCompact K hK P.cocharacter P.iwasawa
    let := quotientCompact K hK (Ps).cocharacter (Ps).iwasawa
    exact translation_factors (commonDecomposition χ P.cocharacter P.centralizer_eq)
      (commonDecomposition χs (Ps).cocharacter (Ps).centralizer_eq) s
      (DynamicCoefficientConjugation.parabolic_mem_conjugation P.cocharacter s)
      (DynamicCoefficientConjugation.levi_mem_conjugation χ s)
      (DynamicCoefficientConjugation.radical_mem_conjugation P.cocharacter s)
      (radical_isClosed P.cocharacter) (radical_isClosed (Ps).cocharacter)
      (DynamicOppositeCanonicalScalar.radical_unimodular P.cocharacter hG)
      (DynamicOppositeCanonicalScalar.radical_unimodular (Ps).cocharacter hG)
      (twistObject χ (unitaryParameter χ z) A) (twistObject χs (unitaryParameter χs zs) As)
      (unitaryTwistEquiv χ s A z)
      (tensorEquiv χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa A (unitaryParameter χ z))
      (tensorEquiv χs hG K hK (Ps).cocharacter (Ps).centralizer_eq (Ps).iwasawa As
        (unitaryParameter χs zs))
      (unitaryTranslation χ s A K K hKK P hG hK hK z) rfl rfl
      (unitaryTranslation_eq χ s A K K hKK P hG hK hK z)

/-- The two factors of a composite are the composites of the individual factors. -/
theorem MapsTensorFactors.comp {V W X Y Z D E L M : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z] [AddCommGroup D] [Module ℂ D]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup L] [Module ℂ L]
    [AddCommGroup M] [Module ℂ M]
    {e : V ⊗[ℂ] W ≃ₗ[ℂ] E} {e' : X ⊗[ℂ] Y ≃ₗ[ℂ] L} {e'' : Z ⊗[ℂ] D ≃ₗ[ℂ] M}
    {S : E → L} {T : L → M} (hS : MapsTensorFactors e e' S) (hT : MapsTensorFactors e' e'' T)
    (U : E → M) (hU : ∀ v, U v = T (S v)) : MapsTensorFactors e e'' U := by
  obtain ⟨f, l, hfl⟩ := hS
  obtain ⟨b, c, hbc⟩ := hT
  refine ⟨b ∘ₗ f, c ∘ₗ l, fun v w => ?_⟩
  exact (hU _).trans ((congrArg T (hfl v w)).trans (hbc (f v) (l w)))

private theorem family_comp_apply {E H X Y Z : Type*} [Monoid H]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z] {ρ : Representation ℂ H X}
    {σ : Representation ℂ H Y} {τ : Representation ℂ H Z}
    (p q : E) (ev : E → ρ.IntertwiningMap τ) (S : ρ.IntertwiningMap σ)
    (T : σ.IntertwiningMap τ) (he : HEq p q) (hq : ev q = T.comp S) (v : X) :
    (ev p).toLinearMap v = T (S v) := by
  rw [eq_of_heq he, hq, Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.comp_apply]

theorem weylTranslatedTensor : WeylTranslatedTensorStatement.{u, uV} := by
  intro F _ _ _ _ G _ _ χ hG A K hK g d dg P Q U z
  have h := U.property.2.2
  let T := h.choose
  have hT := h.choose_spec.1
  have he := h.choose_spec.2.1
  let s := (g : RationalPoint F G.X)
  let hKK := RationalDynamicSource.conjugateCompact_eq_self s K g.property
  have ht := unitaryTranslation_factors F G χ hG A K hK s hKK P z
  have hc := weylTensor F G χs hG As dg.center dg.central dg.quotientMeasure
    dg.squareIntegrable dg.irreducible K hK Ps Q T hT zs
  with_reducible have hu := MapsTensorFactors.comp ht hc
  with_reducible_and_instances refine hu (U.val z).toLinearMap (fun v => ?_)
  with_reducible_and_instances
    exact family_comp_apply U.val
        (ofCommonLevi χ s A K K hKK P hG hK hK Q T)
        (fun L : ComparisonFamily χ A K g P Q => L z)
        (unitaryTranslation χ s A K K hKK P hG hK hK z).toIntertwiningMap (T zs) he
        (by unfold ofCommonLevi; rfl) v

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
