import Langlands.TraceFormula.CuspidalArchimedeanTraceClass
import Langlands.Representation.Archimedean.UnitaryTraceDetection
import Langlands.Representation.Archimedean.GardingDensity
import Langlands.Representation.Unitary.IntegratedActionLeftTranslationProof
import Mathlib.MeasureTheory.Integral.Pi

/-! # A smooth archimedean convolution tensor with nonzero twisted trace -/

noncomputable section

open MeasureTheory Set Filter Topology
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open Langlands.Global hiding InfinitePlace
open Langlands.Global.ArchimedeanGL Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Archimedean Langlands.BaseChange Langlands.Hecke
open scoped CompactlySupported ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.TraceFormula

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 2800000

private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    MeasurableSpace (GeneralLinear n R) := borel _
private local instance {R : Type u} [CommRing R] [TopologicalSpace R] (n : ℕ) :
    BorelSpace (GeneralLinear n R) := ⟨rfl⟩

private local instance {F : Type u} [Field F] (a : InfinitePlace F) (n : ℕ) :
    LocallyCompactSpace (GeneralLinear n a.Completion) := by
  let : LocallyCompactSpace (Matrix (Fin n) (Fin n) a.Completion) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → a.Completion))
  infer_instance

private local instance {F : Type u} [Field F] (a : InfinitePlace F) (n : ℕ) :
    SecondCountableTopology (GeneralLinear n a.Completion) := by
  let : SecondCountableTopology a.Completion := infiniteCompletion_secondCountableTopology F a
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) a.Completion) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → a.Completion))
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) a.Completion)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isInducing_embedProduct.secondCountableTopology

section Local

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private def leftTranslateCompact (g : G) (b : C_c(G, ℂ)) : C_c(G, ℂ) :=
  let t := Homeomorph.mulLeft g⁻¹
  ⟨⟨b ∘ t, b.continuous.comp t.continuous⟩, b.hasCompactSupport.comp_homeomorph t⟩

private theorem convolutionIntegral_leftTranslate [MeasurableSpace G] [BorelSpace G]
    (m : Measure G) [m.IsMulLeftInvariant] (g : G) (b c : C_c(G, ℂ)) (x : G) :
    convolutionIntegral m (leftTranslateCompact g b) c x = convolutionIntegral m b c (g⁻¹ * x) := by
  rw [convolutionIntegral, convolutionIntegral,
    ← integral_mul_left_eq_self (fun y => leftTranslateCompact g b y * c (y⁻¹ * x)) g]
  apply integral_congr_ae
  exact .of_forall fun y => by
    change b (g⁻¹ * (g * y)) * c ((g * y)⁻¹ * x) = b y * c (y⁻¹ * (g⁻¹ * x))
    rw [inv_mul_cancel_left, mul_inv_rev, mul_assoc]

variable {F : Type u} [Field F] (a : InfinitePlace F) (n : ℕ)

local notation "D" => GeneralLinear n a.Completion

private theorem exists_normalizedSmoothCompact_comp
    {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] [FiniteDimensional ℝ M]
    [LocallyCompactSpace Mˣ] [SigmaCompactSpace Mˣ]
    [MeasurableSpace Mˣ] [BorelSpace Mˣ]
    (e : Mˣ ≃ₜ* D) (m : Measure D) [m.IsHaarMeasure] (U : Set D) (hU : U ∈ 𝓝 (1 : D)) :
    ∃ b : C_c(D, ℂ),
      ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℂ) ∞ (b ∘ e) ∧
      tsupport b ⊆ U ∧ (∫ x, b x ∂m) = 1 ∧ (∫ x, ‖b x‖ ∂m) = 1 := by
  let m' := m.map e.symm
  let : m'.IsHaarMeasure := e.symm.isHaarMeasure_map m
  have hh : e ⁻¹' U ∈ 𝓝 (1 : Mˣ) := by
    apply e.continuous.continuousAt.preimage_mem_nhds
    change U ∈ 𝓝 (e (1 : Mˣ))
    rwa [map_one]
  obtain ⟨f, hf, hfs, hU', hmass, hnorm⟩ :=
    exists_normalizedSmoothWeight (A := M) m' (e ⁻¹' U) hh
  let b : C_c(D, ℂ) :=
    ⟨⟨f ∘ e.symm, hf.continuous.comp e.symm.continuous⟩,
      hfs.comp_homeomorph e.symm.toHomeomorph⟩
  have hts : tsupport b = e.symm ⁻¹' tsupport f := tsupport_comp_eq_preimage f e.symm.toHomeomorph
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · change ContMDiff 𝓘(ℝ, M) 𝓘(ℝ, ℂ) ∞ (fun x => f (e.symm (e x)))
    simpa only [e.symm_apply_apply] using hf
  · rw [hts]
    intro x hx
    have hx' : e (e.symm x) ∈ U := hU' hx
    simpa only [e.apply_symm_apply] using hx'
  · change (∫ x, f x ∂Measure.map e.symm.toHomeomorph.toMeasurableEquiv m) = 1 at hmass
    rw [integral_map_equiv] at hmass
    exact hmass
  · change (∫ x, ‖f x‖ ∂Measure.map e.symm.toHomeomorph.toMeasurableEquiv m) = 1 at hnorm
    rw [integral_map_equiv] at hnorm
    exact hnorm

/-- A compact smooth test supported in any identity neighborhood of an actual
infinite completion, with integral and absolute integral both one. -/
theorem exists_normalizedInfiniteLocalTest (m : Measure D) [m.IsHaarMeasure]
    (U : Set D) (hU : U ∈ 𝓝 (1 : D)) :
    ∃ b : C_c(D, ℂ), IsSmoothInfiniteLocalTest a b ∧ tsupport b ⊆ U ∧
      (∫ x, b x ∂m) = 1 ∧ (∫ x, ‖b x‖ ∂m) = 1 := by
  by_cases ha : a.IsReal
  · let e := generalLinearRingEquiv (n := n) (ringEquivRealOfIsReal ha).symm
      (isometryEquivRealOfIsReal ha).symm.continuous (isometryEquivRealOfIsReal ha).continuous
    obtain ⟨b, hb, hu, hm, hn⟩ := exists_normalizedSmoothCompact_comp a n e m U hU
    exact ⟨b, ⟨fun _ => hb, fun hc => ((not_isReal_iff_isComplex.mpr hc) ha).elim⟩, hu, hm, hn⟩
  · let hc := not_isReal_iff_isComplex.mp ha
    let e := generalLinearRingEquiv (n := n) (ringEquivComplexOfIsComplex hc).symm
      (isometryEquivComplexOfIsComplex hc).symm.continuous
      (isometryEquivComplexOfIsComplex hc).continuous
    obtain ⟨b, hb, hu, hm, hn⟩ := exists_normalizedSmoothCompact_comp a n e m U hU
    exact ⟨b, ⟨fun h => (ha h).elim, fun _ => hb⟩, hu, hm, hn⟩

private theorem smooth_leftTranslateCompact (g : D) (b : C_c(D, ℂ))
    (hb : IsSmoothInfiniteLocalTest a b) : IsSmoothInfiniteLocalTest a (leftTranslateCompact g b) := by
  constructor
  · intro h
    let e := generalLinearRingEquiv (n := n) (ringEquivRealOfIsReal h).symm
      (isometryEquivRealOfIsReal h).symm.continuous (isometryEquivRealOfIsReal h).continuous
    change ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) 𝓘(ℝ, ℂ) ∞ (fun x => b (g⁻¹ * e x))
    have he (x) : g⁻¹ * e x = e (e.symm g⁻¹ * x) := by rw [map_mul, e.apply_symm_apply]
    simp only [he]
    exact (hb.1 h).comp (contMDiff_const.mul contMDiff_id)
  · intro h
    let e := generalLinearRingEquiv (n := n) (ringEquivComplexOfIsComplex h).symm
      (isometryEquivComplexOfIsComplex h).symm.continuous (isometryEquivComplexOfIsComplex h).continuous
    change ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) 𝓘(ℝ, ℂ) ∞ (fun x => b (g⁻¹ * e x))
    have he (x) : g⁻¹ * e x = e (e.symm g⁻¹ * x) := by rw [map_mul, e.apply_symm_apply]
    simp only [he]
    exact (hb.2 h).comp (contMDiff_const.mul contMDiff_id)

end Local

section Tensor

variable (F : Type u) [Field F] [NumberField F] (n : ℕ)

set_option hygiene false in
local notation "G∞" => InfiniteAdelicGL F n
set_option hygiene false in
local notation "D" => (fun a : InfinitePlace F => GeneralLinear n (Completion a))
set_option hygiene false in
local notation "coords" => infiniteAdelicGLCoordinates F n
set_option hygiene false in
local notation "test" => archimedeanTensorTest F n

variable (m : ∀ a : InfinitePlace F, Measure (D a)) [∀ a, (m a).IsHaarMeasure]

set_option hygiene false in
local notation "mInf" => infiniteAdelicProductHaar F n m

private theorem integral_archimedeanProduct (f : (a : InfinitePlace F) → D a → ℂ) :
    (∫ x : G∞, ∏ a, f a (coords x a) ∂mInf) = ∏ a, ∫ z, f a z ∂m a := by
  change (∫ x : G∞, ∏ a, f a (coords x a)
    ∂Measure.map (coords).symm.toHomeomorph.toMeasurableEquiv (Measure.pi m)) = _
  rw [integral_map_equiv]
  change (∫ x : (∀ a, D a), ∏ a, f a (coords ((coords).symm x) a) ∂Measure.pi m) = _
  simp only [(coords).apply_symm_apply]
  exact integral_fintype_prod_eq_prod f

private theorem integral_norm_archimedeanTensor (b : ∀ a, C_c(D a, ℂ)) :
    (∫ x : G∞, ‖test b x‖ ∂mInf) = ∏ a, ∫ z, ‖b a z‖ ∂m a := by
  change (∫ x : G∞, ‖test b x‖
    ∂Measure.map (coords).symm.toHomeomorph.toMeasurableEquiv (Measure.pi m)) = _
  rw [integral_map_equiv]
  change (∫ x : (∀ a, D a), ‖test b ((coords).symm x)‖ ∂Measure.pi m) = _
  have hnorm (x : ∀ a, D a) : ‖test b ((coords).symm x)‖ = ∏ a, ‖b a (x a)‖ := by
    change ‖∏ a, b a (coords ((coords).symm x) a)‖ = _
    rw [(coords).apply_symm_apply, norm_prod]
  simp only [hnorm]
  exact integral_fintype_prod_eq_prod (μ := m) (fun (a : InfinitePlace F) (x : D a) => ‖b a x‖)

/-- Convolution of two archimedean pure tensors factors with the product Haar. -/
theorem convolution_archimedeanTensorPair (b c : ∀ a, C_c(D a, ℂ)) (x : G∞) :
    convolutionIntegral mInf (test b) (test c) x =
      ∏ a, convolutionIntegral (m a) (b a) (c a) (coords x a) := by
  rw [convolutionIntegral]
  have he (y : G∞) : test b y * test c (y⁻¹ * x) =
      ∏ a, b a (coords y a) * c a ((coords y a)⁻¹ * coords x a) := by
    change (∏ a, b a (coords y a)) * (∏ a, c a (coords (y⁻¹ * x) a)) = _
    rw [map_mul, map_inv, ← Finset.prod_mul_distrib]
    rfl
  simp_rw [he]
  simpa only [convolutionIntegral] using
    integral_archimedeanProduct F n m (fun a y => b a y * c a (y⁻¹ * coords x a))

private theorem exists_normalizedArchimedeanTensor (U : Set G∞) (hU : U ∈ 𝓝 (1 : G∞)) :
    ∃ b : ∀ a, C_c(D a, ℂ), (∀ a, IsSmoothInfiniteLocalTest a (b a)) ∧
      Function.support (test b : G∞ → ℂ) ⊆ U ∧
      (∫ x, test b x ∂mInf) = 1 ∧ (∫ x, ‖test b x‖ ∂mInf) = 1 := by
  have hU' : (coords).symm ⁻¹' U ∈ 𝓝 (1 : ∀ a, D a) := by
    apply (coords).symm.continuous.continuousAt.preimage_mem_nhds
    change U ∈ 𝓝 ((coords).symm 1)
    rwa [map_one]
  rw [nhds_pi, Filter.mem_pi] at hU'
  obtain ⟨s, -, V, hV, hsub⟩ := hU'
  choose b hb hs hm hn using fun a =>
    exists_normalizedInfiniteLocalTest a n (m a) (V a) (hV a)
  refine ⟨b, hb, ?_, ?_, ?_⟩
  · intro x hx
    have hp : coords x ∈ s.pi V := fun a _ =>
      hs a (subset_tsupport (b a) (fun hz => hx (Finset.prod_eq_zero (Finset.mem_univ a) hz)))
    simpa only [Set.mem_preimage, (coords).symm_apply_apply] using hsub hp
  · change (∫ x : G∞, ∏ a, b a (coords x a) ∂mInf) = 1
    rw [integral_archimedeanProduct F n m (fun a => b a)]
    simp only [hm, Finset.prod_const_one]
  · rw [integral_norm_archimedeanTensor F n m]
    simp only [hn, Finset.prod_const_one]

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (σ : G∞ →* (H →L[ℂ] H))
  (hσn : ∀ g x, ‖σ g x‖ = ‖x‖)
  (hσm : ∀ x, AEStronglyMeasurable (fun g => σ g x) mInf)

/-- A pure smooth test with nonzero twisted trace can be chosen as a pure
tensor of single smooth convolutions at every infinite place. -/
def ArchimedeanTensorTraceDetectionStatement : Prop :=
  (∀ x, Continuous fun g => σ g x) → IsTopologicallyIrreducible σ →
    letI := isHaarMeasure_infiniteAdelicProductHaar F n m
    HasSmoothKernelTraceClass F n mInf σ hσn hσm →
    ∀ A : H →L[ℂ] H, Function.Surjective A →
    ∃ l r b : ∀ a, C_c(D a, ℂ),
      (∀ a, IsSmoothInfiniteLocalTest a (l a) ∧ IsSmoothInfiniteLocalTest a (r a) ∧
        IsSmoothInfiniteLocalTest a (b a) ∧ convolutionIntegral (m a) (l a) (r a) = (b a : D a → ℂ)) ∧
      ∃ hb : Integrable (test b) mInf,
        let T := integratedIsometricAction mInf σ hσn hσm (test b) hb
        IsTraceClass T ∧ operatorTrace (T ∘L A) ≠ 0

theorem archimedeanTensorTraceDetection : ArchimedeanTensorTraceDetectionStatement F n m σ hσn hσm := by
  intro hcont hirr
  dsimp only
  intro htrace A hA
  let : (mInf).IsHaarMeasure := isHaarMeasure_infiniteAdelicProductHaar F n m
  let : SecondCountableTopology G∞ := ArchimedeanUnitary.infiniteGL_secondCountableTopology F n
  let : Nontrivial H := hirr.1
  obtain ⟨v₀, hv⟩ := exists_ne (0 : H)
  let ε := ‖v₀‖ / 3
  have he : 0 < ε := div_pos (norm_pos_iff.mpr hv) (by norm_num)
  let U := {g : G∞ | ‖σ g v₀ - v₀‖ < ε}
  have hU : U ∈ 𝓝 (1 : G∞) := by
    apply (isOpen_lt ((hcont v₀).sub continuous_const).norm continuous_const).mem_nhds
    change ‖σ 1 v₀ - v₀‖ < ε
    simpa only [map_one, one_apply_eq_self, sub_self, norm_zero] using he
  obtain ⟨b, hb, hbU, hmass, hnorm⟩ := exists_normalizedArchimedeanTensor F n m U hU
  let κ := test b
  have hκ : Integrable κ mInf := κ.continuous.integrable_of_hasCompactSupport κ.hasCompactSupport
  let T := integratedIsometricAction mInf σ hσn hσm κ hκ
  have hT : IsTraceClass T := htrace (archimedeanSmoothTensor b hb) hκ
  have hTnorm : ‖T‖ ≤ 1 := by
    calc
      _ ≤ ∫ g, ‖test b g‖ ∂mInf := integratedIsometricAction_norm_le mInf σ hσn hσm κ hκ
      _ = 1 := hnorm
  have hnear : ‖T v₀ - v₀‖ ≤ ε := by
    have hc : (∫ g, κ g • v₀ ∂mInf) = v₀ := by rw [integral_smul_const, hmass, one_smul]
    have hie := isometricActionIntegrand_integrable mInf σ hσn hσm κ hκ v₀
    have hdiff : T v₀ - v₀ = ∫ g, κ g • (σ g v₀ - v₀) ∂mInf := by
      calc
        _ = (∫ g, κ g • σ g v₀ ∂mInf) - ∫ g, κ g • v₀ ∂mInf := by rw [hc]; rfl
        _ = _ := by
          rw [← integral_sub hie (hκ.smul_const v₀)]
          simp only [smul_sub]
    rw [hdiff]
    apply (norm_integral_le_of_norm_le (hκ.norm.mul_const ε) (.of_forall fun g => ?_)).trans
    · rw [integral_mul_const, hnorm, one_mul]
    · by_cases hz : κ g = 0
      · simp [hz]
      · have hn := hbU hz
        change ‖σ g v₀ - v₀‖ < ε at hn
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left hn.le (norm_nonneg _)
  have hsq : T (T v₀) ≠ 0 := by
    have hbnd : ‖T (T v₀) - v₀‖ ≤ ε + ε := by
      calc
        _ = ‖T (T v₀ - v₀) + (T v₀ - v₀)‖ := by rw [map_sub, sub_add_sub_cancel]
        _ ≤ ‖T (T v₀ - v₀)‖ + ‖T v₀ - v₀‖ := norm_add_le _ _
        _ ≤ ‖T‖ * ‖T v₀ - v₀‖ + ‖T v₀ - v₀‖ := add_le_add_left (T.le_opNorm _) _
        _ ≤ ε + ε := by
          exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hTnorm).trans hnear) hnear
    intro hz
    rw [hz, zero_sub, norm_neg] at hbnd
    dsimp [ε] at hbnd
    linarith [norm_pos_iff.mpr hv]
  let B := (T ∘L T) ∘L A
  have hB : IsTraceClass B :=
    isTraceClass_precomp _ A (isTraceClass_precomp _ T hT)
  have hBne : B ≠ 0 := by
    obtain ⟨x, hx⟩ := hA v₀
    intro h
    apply hsq
    have heq : T (T (A x)) = 0 := congrArg (fun R : H →L[ℂ] H => R x) h
    rwa [hx] at heq
  have hσi (g : G∞) := (LinearMap.norm_map_iff_inner_map_map (σ g)).mp (hσn g)
  obtain ⟨g, hg⟩ := unitaryTraceDetection G∞ H σ hσi hirr B hB hBne
  let l (a : InfinitePlace F) := leftTranslateCompact (coords g a) (b a)
  let b₂ (a : InfinitePlace F) := infiniteCompactConvolutionPower a n (m a) (b a) 1
  let c (a : InfinitePlace F) := leftTranslateCompact (coords g a) (b₂ a)
  have hpow (a : InfinitePlace F) :
      (b₂ a : D a → ℂ) = convolutionIntegral (m a) (b a) (b a) := by
    have h := positiveConvolutionPower_succ (m a) (f := (b a : D a → ℂ))
      (b a).continuous (b a).hasCompactSupport 0
    rw [positiveConvolutionPower_zero] at h
    funext z
    change positiveConvolutionPower (m a) (b a) 1 z = _
    exact congrFun h z
  have hc (a : InfinitePlace F) :
      convolutionIntegral (m a) (l a) (b a) = (c a : D a → ℂ) := by
    funext y
    rw [show l a = leftTranslateCompact (coords g a) (b a) from rfl, convolutionIntegral_leftTranslate]
    exact (congrFun (hpow a) ((coords g a)⁻¹ * y)).symm
  have hcs (a : InfinitePlace F) : IsSmoothInfiniteLocalTest a (c a) :=
    smooth_leftTranslateCompact a n _ _
      (isSmoothInfiniteLocalTest_infiniteCompactConvolutionPower a n (m a) (b a) (hb a) 1)
  refine ⟨l, b, c, fun a => ⟨smooth_leftTranslateCompact a n _ _ (hb a), hb a, hcs a, hc a⟩, ?_⟩
  have hcint : Integrable (test c) mInf := (test c).continuous.integrable_of_hasCompactSupport
    (test c).hasCompactSupport
  refine ⟨hcint, htrace (archimedeanSmoothTensor c hcs) hcint, ?_⟩
  obtain ⟨hConv, hOp⟩ := integratedActionConvolution G∞ H mInf σ hσn hσm κ κ hκ hκ
  let κ₂ : G∞ → ℂ := convolutionIntegral mInf κ κ
  have hOp' : integratedIsometricAction mInf σ hσn hσm κ₂ hConv = T ∘L T := hOp
  have hc_eq (y : G∞) : test c y = κ₂ (g⁻¹ * y) := by
    rw [show κ₂ = convolutionIntegral mInf (test b) (test b) from rfl,
      convolution_archimedeanTensorPair F n m]
    change (∏ a, b₂ a ((coords g a)⁻¹ * coords y a)) = _
    apply Finset.prod_congr rfl
    intro a _
    have he : coords (g⁻¹ * y) a = (coords g a)⁻¹ * coords y a := by
      rw [map_mul (coords), map_inv (coords)]
      rfl
    rw [he]
    exact congrFun (hpow a) ((coords g a)⁻¹ * coords y a)
  have hcOp : integratedIsometricAction mInf σ hσn hσm (test c) hcint = σ g ∘L (T ∘L T) := by
    ext1 x
    change (∫ y, test c y • σ y x ∂mInf) = σ g ((T ∘L T) x)
    simp_rw [hc_eq]
    rw [← hOp']
    exact ((integratedActionLeftTranslation G∞ H mInf σ hσn hσm κ₂ hConv x g).2).symm
  rw [hcOp, ContinuousLinearMap.comp_assoc]
  exact hg

end Tensor

end Langlands.TraceFormula
