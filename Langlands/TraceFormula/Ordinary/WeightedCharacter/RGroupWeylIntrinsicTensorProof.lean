import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylIntrinsicTensor
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupWeylTranslatedTensorProof
import Langlands.Representation.Plancherel.LeviCompactCoefficients
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionActual

/-! # Tensor transport to the intrinsic semistandard coefficient fibers -/

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency.types true

universe u uV uW

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel Langlands.Induction
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

open WeylOrbits WeylSections WeylComparison ActualConjugateLeviCoherence

attribute [local instance]
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2

open CoefficientConjugation

private theorem tensor_change {H V W X Y E L : Type*} [Monoid H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup L] [Module ℂ L]
    {ρ : Representation ℂ H E} {σ : Representation ℂ H L}
    (S : V ⊗[ℂ] W ≃ₗ[ℂ] E) (T : X ⊗[ℂ] Y ≃ₗ[ℂ] L) (U : ρ.Equiv σ)
    (f : V ≃ₗ[ℂ] X) (g : W ≃ₗ[ℂ] Y)
    (h : ∀ v w, U (S (v ⊗ₜ[ℂ] w)) = T (f v ⊗ₜ[ℂ] g w)) :
    MapsTensorFactors S T U.toIntertwiningMap ∧
      MapsTensorFactors T S U.symm.toIntertwiningMap := by
  refine ⟨⟨f.toLinearMap, g.toLinearMap, h⟩, ?_⟩
  refine ⟨f.symm.toLinearMap, g.symm.toLinearMap, fun x y => ?_⟩
  simp only [Representation.Equiv.coe_toIntertwiningMap, LinearEquiv.coe_coe]
  apply U.injective
  simp only [Representation.Equiv.toLinearEquiv_apply, Representation.Equiv.coe_toIntertwiningMap]
  rw [Representation.Equiv.apply_symm_apply, h, f.apply_symm_apply, g.apply_symm_apply]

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

set_option hygiene false in
local notation "Ag" => (conjugationFunctor g hM).obj A

/-- The three successive equivalences are translation, change of normalization
and pointwise transport by the inducing equivalence. -/
theorem intrinsic_change
    (S : (Induction.BinaryTensor.external
        ((DynamicNormalization.leviTwistedInductionFunctor h hc).obj A).representation
        ((DynamicNormalization.leviTwistedInductionFunctor h hc).obj A.contragredient).representation).Equiv
      (leviProductInducedCoefficientObject h hc A).representation)
    (T : (Induction.BinaryTensor.external
        ((normalizedInductionFunctor k hc').obj B).representation
        ((normalizedInductionFunctor k hc').obj B.contragredient).representation).Equiv
      (productInducedCoefficientObject k hc' B).representation)
    (U₀ : (leviProductInducedCoefficientObject h hc A).representation.Equiv
      (productInducedCoefficientObject k hc' Ag).representation)
    (hS : S = leviNormalizedProductInductionTensorEquiv h h hc hc hδ hδ A A.contragredient)
    (hT : T = normalizedProductInductionTensorEquiv k k hc' hc' B B.contragredient)
    (hU₀ : U₀ = (leviCoefficientLeftTranslation h k g hP hM hU' hc hc' hδ hδ' A).trans
      (productInducedCoefficientLeviEquiv k hc' Ag hδ').symm) :
    MapsTensorFactors S.toLinearEquiv T.toLinearEquiv
      (U₀.trans (productInducedCoefficientTransport k hc' e)).toIntertwiningMap ∧
    MapsTensorFactors T.toLinearEquiv S.toLinearEquiv
      (U₀.trans (productInducedCoefficientTransport k hc' e)).symm.toIntertwiningMap := by
  subst S T U₀
  let f := ((leviLeftTranslation h k g hP hM hU' hc hc' hδ hδ' A).trans
    (normalizedInductionLeviEquiv k hc' hδ' Ag).symm).trans (normalizedInductionEquivOfEquiv k hc' e)
  let l := ((leviDualLeftTranslation h k g hP hM hU' hc hc' hδ hδ' A).trans
    (normalizedInductionLeviEquiv k hc' hδ' (Ag).contragredient).symm).trans
      (normalizedInductionEquivOfEquiv k hc' (A := (Ag).contragredient) (B := B.contragredient)
        (smoothContragredientEquiv e.symm))
  refine tensor_change _ _ _ f.toLinearEquiv l.toLinearEquiv (fun v w => ?_)
  simp only [Representation.Equiv.toLinearEquiv_apply, Representation.Equiv.coe_toIntertwiningMap,
    Representation.Equiv.trans_apply]
  rw [leviCoefficientLeftTranslation_tmul, CompactInduction.productInducedCoefficientLeviEquiv_symm_tensor,
    externalInductionLeviEquiv_symm_tmul, productInducedCoefficientTransport_tensor]
  rfl

end TranslationLaw

open Langlands.AlgebraicGeometry.PointTopology
open ActualCommonLeviCoherence DynamicCommonLeviComposition DynamicCommonLeviCompact
open ActualCommonLeviTensor CoefficientFiber
open ActualCommonLeviV3 (unitaryParameter)
open ActualConjugateLeviV3 (unitaryConjugateParameter)

private theorem tensor_triple {V W X Y Z D P Q E L M N : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z] [AddCommGroup D] [Module ℂ D]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup L] [Module ℂ L]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {a : V ⊗[ℂ] W ≃ₗ[ℂ] E} {b : X ⊗[ℂ] Y ≃ₗ[ℂ] L}
    {c : Z ⊗[ℂ] D ≃ₗ[ℂ] M} {d : P ⊗[ℂ] Q ≃ₗ[ℂ] N}
    {S : E → L} {T : L → M} {R : M → N}
    (hS : MapsTensorFactors a b S) (hT : MapsTensorFactors b c T)
    (hR : MapsTensorFactors c d R) (U : E → N) (hU : ∀ v, U v = R (T (S v))) :
    MapsTensorFactors a d U :=
  (hS.comp hT (T ∘ S) (fun _ => rfl)).comp hR U hU

section Fibers

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : S.toGrp ⟶ G} {p q : SemistandardSpectralIndex i}
  {hG : IsConnectedReductive G}
  (r : CocharacterPresentation hG p) (r' : CocharacterPresentation hG q)
  (d : CompactData p) (d' : CompactData q)

set_option hygiene false in
local notation "Hp" => rationalPoints G

section Single

variable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hχ : Dynamic.centralizer χ = p.levi) (K : OpenSubgroup Hp)
  (hK : IsCompact (K : Set Hp))
  (hIw : ∀ x : Hp, ∃ y : DynamicOppositeStandardIntertwining.parabolic r.hom,
    ∃ k : K, x = (y : Hp) * (k : Hp))
  (A : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi χ))
  (z : unramifiedCharacters (DynamicOppositeStandardIntertwining.normCharacters χ)) (B : SmoothRep.{0, u, uW} ℂ (levi p))
  (e : (intrinsicInducing χ hχ (twistObject χ z A)).representation.Equiv B.representation)

set_option hygiene false in
local notation "Ep" => tensorEquiv χ hG K hK r.hom (r.levi_eq.trans hχ.symm) hIw A z
set_option hygiene false in
local notation "Up" => (fiberEquiv r d χ hχ (twistObject χ z A)).trans
  (productInducedCoefficientTransport (decomposition p) (isClosed_radical p) e)

private theorem intrinsic_fiber_change :
    MapsTensorFactors (Ep).toLinearEquiv (intrinsicTensor d B).toLinearEquiv
      (Up).toIntertwiningMap ∧
    MapsTensorFactors (intrinsicTensor d B).toLinearEquiv (Ep).toLinearEquiv
      (Up).symm.toIntertwiningMap := by
  have hp : ∀ x : Hp, x ∈ parabolic p ↔
      (1 : Hp)⁻¹ * x * 1 ∈ DynamicOppositeStandardIntertwining.parabolic r.hom := by
    have hp' : DynamicOppositeStandardIntertwining.parabolic r.hom = parabolic p :=
      congrArg (fun P : SubgroupFunctor G => P.carrier (Over.mk (𝟙 _))) r.parabolic_eq
    intro x
    simp only [inv_one, one_mul, mul_one, hp']
  have hu : ∀ x : Hp, x ∈ radical p ↔
      (1 : Hp)⁻¹ * x * 1 ∈ DynamicOppositeStandardIntertwining.radical r.hom := by
    have hu' : DynamicOppositeStandardIntertwining.radical r.hom = radical p :=
      congrArg (fun U : SubgroupFunctor G => U.carrier (Over.mk (𝟙 _))) r.radical_eq
    intro x
    simp only [inv_one, one_mul, mul_one, hu']
  let := quotientCompact K hK r.hom hIw
  let := Induction.compactSpace_leftQuotient_of_compact_representatives (parabolic p)
    d.isCompact (fun x => by
      obtain ⟨y, k, hx⟩ := d.factorization x
      exact ⟨y, y.property, k, k.property, hx⟩)
  exact intrinsic_change (commonDecomposition χ r.hom (r.levi_eq.trans hχ.symm))
    (decomposition p) 1 hp (leviMembership χ hχ) hu
    (DynamicOppositeStandardIntertwining.radical_isClosed r.hom) (isClosed_radical p)
    (DynamicOppositeCanonicalScalar.radical_unimodular r.hom hG) (radical_isUnimodular hG r)
    (twistObject χ z A) B e Ep (intrinsicTensor d B) (fiberEquiv r d χ hχ (twistObject χ z A))
    rfl rfl rfl

end Single

variable (hP : torusCentralizer i ≤ p.levi)
  (n : CompactLift (p := p) (q := q) hP d.compact)
  (hK : d'.compact = d.compact)
  (A : SmoothRep.{0, u, uV} ℂ (levi p))

set_option hygiene false in
local notation "χ" => r.hom
set_option hygiene false in
local notation "nK" => compactPoint hP d.compact n
set_option hygiene false in
local notation "g" => (nK : Hp)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => (χ ≫ (G.innerIso g).hom)
set_option hygiene false in
local notation "hc" => conjugateAnchor_eq hP d.compact n χ r.levi_eq
set_option hygiene false in
local notation "B" => dynamicInducing r A
set_option hygiene false in
local notation "Bg" => conjugateRepresentation χ g B
set_option hygiene false in
local notation "Ag" => (conjugationFunctor g (conjugationMembership hP d.compact n)).obj A
set_option hygiene false in
local notation "P₀" => sourceParabolic r d
set_option hygiene false in
local notation "P₁" => targetParabolic r r' d d' hP n hK
set_option hygiene false in
local notation "zs" => unitaryParameter χ 1
set_option hygiene false in
local notation "zt" => unitaryParameter χg (unitaryConjugateParameter χ g 1)

private theorem source_tensor :
    MapsTensorFactors (intrinsicTensor d A).toLinearEquiv
      (tensorEquiv χ hG d.compact d.isCompact (P₀).cocharacter (P₀).centralizer_eq
        (P₀).iwasawa B zs).toLinearEquiv
      (sourceFiberEquiv r d A).symm.toIntertwiningMap := by
  unfold sourceFiberEquiv
  have h := intrinsic_fiber_change r d χ r.levi_eq d.compact d.isCompact (P₀).iwasawa
    B zs A
  delta sourceParabolic
  delta comparisonParabolic
  with_reducible_and_instances exact (h _).2

private theorem target_tensor :
    MapsTensorFactors
      (tensorEquiv χg hG d.compact d.isCompact (P₁).cocharacter (P₁).centralizer_eq
        (P₁).iwasawa Bg zt).toLinearEquiv (intrinsicTensor d' Ag).toLinearEquiv
      (targetFiberEquiv r r' d d' hP n A).toIntertwiningMap := by
  unfold targetFiberEquiv
  have h := intrinsic_fiber_change r' d' χg hc d.compact d.isCompact (P₁).iwasawa
    Bg zt Ag
  delta targetParabolic
  with_reducible_and_instances exact (h _).1

private theorem unit_tensor (D : LeviNormalization χ B) (Dg : LeviNormalization χg Bg)
    (U : ActualComparison χ hG B d.compact d.isCompact nK D Dg P₀ P₁) :
    MapsTensorFactors
      (tensorEquiv χ hG d.compact d.isCompact (P₀).cocharacter (P₀).centralizer_eq
        (P₀).iwasawa B zs).toLinearEquiv
      (tensorEquiv χg hG d.compact d.isCompact (P₁).cocharacter (P₁).centralizer_eq
        (P₁).iwasawa Bg zt).toLinearEquiv (U.val 1).toLinearMap := by
  have wt := weylTranslatedTensor.{u, uV}
  unfold WeylTranslatedTensorStatement at wt
  with_reducible_and_instances exact wt F G χ hG B d.compact d.isCompact nK D Dg P₀ P₁ U 1

private theorem comparison_tensor (D : LeviNormalization χ B) (Dg : LeviNormalization χg Bg)
    (U : ActualComparison χ hG B d.compact d.isCompact nK D Dg P₀ P₁) :
    MapsTensorFactors (intrinsicTensor d A).toLinearEquiv (intrinsicTensor d' Ag).toLinearEquiv
      (comparisonAtOne r r' d d' hP n hK A (by with_reducible_and_instances exact U.val)).toLinearMap := by
  have hs := source_tensor r d A
  have ht := target_tensor r r' d d' hP n hK A
  have hu := unit_tensor r r' d d' hP n hK A D Dg U
  with_reducible have h := tensor_triple hs hu ht
  refine h _ (fun v => ?_)
  rfl

end Fibers

theorem weylIntrinsicTensor : WeylIntrinsicTensorStatement.{u, uV} := by
  intro F _ _ _ _ G _ _ hG S i p q m d d' hP n π r r' hK D T hT A
  obtain ⟨U, he⟩ := actualFamily_certified m d d' hP n π r r' hK D A T hT
  have ht := comparison_tensor r r' d d' hP n hK A.val.obj _ _ U
  delta certifiedUnitaryFamily at he
  rw [eq_of_heq he]
  exact ht

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
