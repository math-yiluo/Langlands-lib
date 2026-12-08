import Langlands.TraceFormula.BaseChangeSmoothingGlobalization
import Langlands.TraceFormula.GeneralLinearSimpleWeightedTraceFormulaProof
import Langlands.TraceFormula.GeneralLinearTensorCuspidalHilbertSchmidtPositiveRank
import Langlands.TraceFormula.GeneralLinearTensorSimpleTraceFormulaReduction
import Langlands.TraceFormula.GlobalizationQuotientConvolution
import Langlands.TraceFormula.SimpleWeightedGeometricExpansionSum

/-!
# Weighted simple trace formula for smooth adelic tensors

Dixmier–Malliavin factorization gives a finite sum of convolutions with the same finite
right factor and with support over that factor's support. Each summand has a weighted
geometric expansion. Linearity of integration and of the trace gives the expansion of
the entire tensor, with the positive-factor average of the entire tensor as its test.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Filter
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.QuotientIntegration Langlands.JacquetLanglands
open Langlands.Analysis Langlands.Analysis.OperatorIdeals

namespace Langlands.TraceFormula

attribute [local instance] generalLinearSimpleTraceIsAffine generalLinearSimpleTraceSmooth

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)

variable (F : Type u) [Field F] [NumberField F] (n : ℕ)
  (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive GLₙ)
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ GLₙ)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
  (hc : IsCentral i) [(Measure.haar : Measure (normOneSubgroup F GLₙ)).IsMulRightInvariant]

local notation "A" => AdelicGroupPoints F GLₙ
local notation "G₁" => normOneSubgroup F GLₙ
local notation "Γ" => rationalNormOneSubgroup F GLₙ
local notation "Q" => PositiveRationalQuotient F GLₙ T i
local notation "ν" => positiveRationalQuotientHaarMeasure F GLₙ T i
local notation "H" => Lp ℂ 2 ν
local notation "μ" => (Measure.haar : Measure A)
local notation "S" => fullAEL2CuspidalSubmodule F GLₙ hPD hG T i hi I e hc
local notation "R" => haarQuotientL2IntegratedAction F GLₙ T i hi I e hc μ
local notation "tensor" => pullbackCompactAdelicTensor F n
  (ContinuousMulEquiv.toHomeomorph (GeneralLinearGroupPoints.adelicHomeomorph F n))
local notation "average" => globalizationNormOneAverage F GLₙ T i hi I e hc

private theorem convolution_mem_cuspidalSubmodule (f₁ f₂ : C_c(A, ℂ))
    (hf : Integrable (Hecke.convolutionIntegral μ f₁ f₂) μ)
    (hrad : ∀ (P : ProperRationalParabolic GLₙ) (x y : A),
      ∫ z, f₂ (x * (z : A) * y) ∂properParabolicHaarMeasure F GLₙ hPD hG P = 0)
    (x : H) :
    R (Hecke.convolutionIntegral μ f₁ f₂) hf x ∈ S := by
  have hf₁ : Integrable f₁ μ := f₁.continuous.integrable_of_hasCompactSupport f₁.hasCompactSupport
  have hf₂ : Integrable f₂ μ := f₂.continuous.integrable_of_hasCompactSupport f₂.hasCompactSupport
  obtain ⟨_, hconv⟩ := integratedActionConvolution A H μ
    (haarQuotientL2BoundedRightAction F GLₙ T i hi I e hc)
    (norm_haarQuotientL2BoundedRightAction F GLₙ T i hi I e hc)
    (haarQuotientL2Orbit_aestronglyMeasurable F GLₙ T i hi I e hc μ) f₁ f₂ hf₁ hf₂
  change R (Hecke.convolutionIntegral μ f₁ f₂) hf = (R f₁ hf₁).comp (R f₂ hf₂) at hconv
  rw [hconv, ContinuousLinearMap.comp_apply]
  exact haarQuotientL2IntegratedAction_mem_fullAEL2CuspidalSubmodule
    F GLₙ hPD hG T i hi I e hc μ f₁ hf₁ _
    (groupSchemeCuspidalImage F GLₙ hPD hG T i hi I e hc f₂ hf₂ hrad x)

/-- The weighted simple trace formula for one smooth compact tensor in positive rank.
The finite factor guarantees radical vanishing for every archimedean kernel and regular
elliptic support at `v`. The unweighted operator is trace class with cuspidal range,
and the trace of its composition with the character multiplier has a weighted expansion. -/
def GeneralLinearWeightedTensorSimpleTraceFormulaStatement : Prop :=
  ∀ (_hn : 0 < n)
    (ω : A →* Circle) (_hω : Continuous ω)
    (_hΓ : ∀ g ∈ positiveRationalSubgroup F GLₙ T i, ω g = 1)
    (ωQ : Q → ℂ) (_hωQ : ∀ g : A,
      ωQ (LeftCosetSpace.mk (positiveRationalSubgroup F GLₙ T i) g) = (ω g : ℂ))
    (M : H →L[ℂ] H) (_hM : ∀ x : H, (M x : Q → ℂ) =ᵐ[ν] fun q => ωQ q * x q)
    (a : ArchimedeanGL.SmoothCompactKernel F n) (b : CompactFiniteGLTest F n)
    (_hrad : ∀ (a' : ArchimedeanGL.SmoothCompactKernel F n)
        (P : ProperRationalParabolic GLₙ) (x y : A),
      ∫ z, tensor a' b (x * (z : A) * y) ∂properParabolicHaarMeasure F GLₙ hPD hG P = 0)
    (v : Langlands.Global.FinitePlace F)
    (_hell : ∀ y ∈ tsupport b.val, IsRegularElliptic (FiniteAdelicGL.localProjection F n v y)),
    let f := tensor a b
    ∃ hf : Integrable f μ,
      IsTraceClass (R f hf) ∧ (∀ x, R f hf x ∈ S) ∧ IsTraceClass ((R f hf).comp M) ∧
      GeneralLinearGeometricExpansionAt F n v (average f) (fun r =>
        SimpleWeightedGeometricExpansion Γ (ω.comp (Subgroup.subtype G₁)) Measure.haar (average f)
          (operatorTrace ((R f hf).comp M)) r)

set_option maxHeartbeats 2400000 in
/-- Apply the weighted formula to the Dixmier–Malliavin convolution pieces and merge their
geometric expansions. -/
theorem generalLinearWeightedTensorSimpleTraceFormula :
    GeneralLinearWeightedTensorSimpleTraceFormulaStatement F n hPD hG T i hi I e hc := by
  classical
  intro hn ω hω hΓ ωQ hωQ M hM a b hrad v hell
  let _ : MeasurableSpace (AdelicGL F n) := borel _
  have : BorelSpace (AdelicGL F n) := ⟨rfl⟩
  let _ : MeasurableSpace (InfiniteAdelicGL F n) := ArchimedeanGL.borelMeasurableSpace F n
  have : BorelSpace (InfiniteAdelicGL F n) := ArchimedeanGL.borelMeasurableSpace_borelSpace F n
  let φ := GeneralLinearGroupPoints.adelicHomeomorph F n
  have : (Measure.map φ μ).IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map μ φ
  obtain ⟨K, hK, hKb, N, α, α', -, hsum⟩ :=
    CompactSmoothAdelicGLTest.exists_eq_sum_convolution_subgroupIndicator F n (Measure.map φ μ)
      a b Filter.univ_mem
  let b₁ := CompactFiniteGLTest.subgroupIndicator F n K hK
  let f₁ (k : Fin N) := tensor (α k) b₁
  let f₂ (k : Fin N) := tensor (α' k) b
  let g (k : Fin N) := Hecke.convolutionIntegral μ (f₁ k) (f₂ k)
  have hmap (k : Fin N) (x : A) :
      g k x = Hecke.convolutionIntegral (Measure.map φ μ)
        (adelicTestTensor F n (α k) b₁) (adelicTestTensor F n (α' k) b) (φ x) :=
    Hecke.convolutionIntegral_comp_continuousMulEquiv φ μ
      (adelicTestTensor F n (α k) b₁) (adelicTestTensor F n (α' k) b) x
  have hg (k : Fin N) (x : A) :
      g k x =
        (∫ z, (α k).val.val z * (α' k).val.val (z⁻¹ * AdelicGL.infinite F n (φ x))
          ∂finiteSliceMeasure F n (Measure.map φ μ) K) * b.val (AdelicGL.finite F n (φ x)) := by
    rw [hmap]
    exact CompactSmoothAdelicGLTest.convolution_tensor_subgroupIndicator F n (Measure.map φ μ)
      K hK b hKb (α k) (α' k) (φ x)
  have hsupport (k : Fin N) (x : A) (hx : x ∈ tsupport (g k)) :
      IsRegularElliptic (FiniteAdelicGL.localProjection F n v (AdelicGL.finite F n (φ x))) := by
    apply hell
    have hclosed : IsClosed ((fun x => AdelicGL.finite F n (φ x)) ⁻¹' tsupport b.val) :=
      (isClosed_tsupport _).preimage ((AdelicGL.finite F n).continuous.comp φ.continuous)
    refine closure_minimal (fun y hy => ?_) hclosed hx
    by_contra hb
    exact hy (by rw [hg, image_eq_zero_of_notMem_tsupport hb, mul_zero] : g k y = 0)
  let Fk (k : Fin N) : C_c(A, ℂ) :=
    ⟨⟨g k, continuous_convolution_compactlySupported μ (f₁ k) (f₂ k)⟩,
      hasCompactSupport_convolution_compactlySupported μ (f₁ k) (f₂ k)⟩
  let FkOne (k : Fin N) := average (Fk k)
  let f := tensor a b
  let fOne := average f
  let ω₁ := ω.comp (Subgroup.subtype G₁)
  have hpiece (k : Fin N) : ∃ hk : Integrable (g k) μ,
      IsTraceClass (R (g k) hk) ∧ (∀ x, R (g k) hk x ∈ S) ∧
      IsTraceClass ((R (g k) hk).comp M) ∧
      GeneralLinearGeometricExpansionAt F n v (FkOne k) (fun r =>
        SimpleWeightedGeometricExpansion Γ ω₁ Measure.haar (FkOne k)
          (operatorTrace ((R (g k) hk).comp M)) r) := by
    have hHS₁ := generalLinearTensorCuspidalHilbertSchmidt_of_pos
      F n hn hPD hG T i hi I e hc (α k) b₁
    have hHS₂ := generalLinearTensorCuspidalHilbertSchmidt_of_pos
      F n hn hPD hG T i hi I e hc (α' k) b
    obtain ⟨hk, htc⟩ := groupSchemeFullL2TraceClass F GLₙ hPD hG T i hi I e hc
      (f₁ k) (f₂ k) hHS₁ hHS₂ (hrad (α' k))
    obtain ⟨_, htcM, m, r, hdist, hellr, hcover, hterms⟩ :=
      generalLinearSimpleWeightedTraceFormula F n hPD hG T i hi I e hc ω hω hΓ ωQ hωQ M hM
        (f₁ k) (f₂ k) hHS₁ hHS₂ (hrad (α' k)) v (hsupport k)
    exact ⟨hk, htc, convolution_mem_cuspidalSubmodule F n hPD hG T i hi I e hc
      (f₁ k) (f₂ k) hk (hrad (α' k)), htcM, m, r, hdist, hellr, hcover, hterms⟩
  choose hk htc hrange htcM hexp using hpiece
  have hfg : (f : A → ℂ) = ∑ k, g k := by
    funext x
    change adelicTestTensor F n a b (φ x) = (∑ k, g k) x
    rw [Finset.sum_apply, hsum (φ x)]
    exact Finset.sum_congr rfl fun k _ => (hmap k x).symm
  have hf : Integrable f μ := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hR : R f hf = ∑ k, R (g k) (hk k) := by
    let π := haarQuotientL2BoundedRightAction F GLₙ T i hi I e hc
    let hnorm := norm_haarQuotientL2BoundedRightAction F GLₙ T i hi I e hc
    let hmeas := haarQuotientL2Orbit_aestronglyMeasurable F GLₙ T i hi I e hc μ
    change integratedIsometricAction μ π hnorm hmeas f hf =
      ∑ k, integratedIsometricAction μ π hnorm hmeas (g k) (hk k)
    rw [integratedIsometricAction_congr _ _ _ _ hfg hf (hfg ▸ hf), integratedIsometricAction_sum]
  have htrace := operatorTrace_finsetSum Finset.univ (fun k => R (g k) (hk k)) (fun k _ => htc k)
  have htraceM := operatorTrace_finsetSum Finset.univ (fun k => (R (g k) (hk k)).comp M)
    (fun k _ => htcM k)
  have hRM : (R f hf).comp M = ∑ k, (R (g k) (hk k)).comp M := by
    rw [hR, ContinuousLinearMap.finsetSum_comp]
  have hOne : (fun x => ∑ k, FkOne k x) = (fOne : G₁ → ℂ) := by
    funext x
    simp only [fOne, FkOne, globalizationNormOneAverage_apply]
    simp_rw [hfg, Finset.sum_apply]
    exact (integral_finsetSum _ fun k _ =>
      integrable_comp_positivePointMap_mul F GLₙ T i hi I e hc
        (Fk k).continuous (Fk k).hasCompactSupport x).symm
  have hΓ₁ : ∀ z ∈ Γ, ω₁ z = 1 := by
    rintro z ⟨q, rfl⟩
    exact hΓ _ (rationalSubgroup_le_positiveRationalSubgroup F GLₙ T i ⟨q, rfl⟩)
  refine ⟨hf, hR.symm ▸ htrace.1, ?_, hRM.symm ▸ htraceM.1, ?_⟩
  · intro x
    rw [hR, sum_apply]
    exact Submodule.sum_mem S (fun k _ => hrange k x)
  · change GeneralLinearGeometricExpansionAt F n v fOne _
    unfold GeneralLinearGeometricExpansionAt
    rw [← hOne, hRM, htraceM.2]
    exact simpleWeightedGeometricExpansionSum Γ ω₁ Measure.haar
      (fun z : G₁ => IsRegularElliptic (FiniteAdelicGL.localProjection F n v
        (AdelicGL.finite F n (φ z))))
      (hω.comp continuous_subtype_val) hΓ₁ N (fun k => FkOne k)
      (fun k => operatorTrace ((R (g k) (hk k)).comp M))
      (fun k => (FkOne k).continuous) hexp

end Langlands.TraceFormula
