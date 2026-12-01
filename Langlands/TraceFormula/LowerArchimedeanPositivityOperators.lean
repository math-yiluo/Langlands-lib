import Langlands.Analysis.OperatorTraceProof
import Langlands.Analysis.TraceClassIdealProof
import Langlands.Analysis.Local.CompactQuotientSmoothTraceClassReduction
import Langlands.TraceFormula.SymmetricIntegratedAction
import Langlands.TraceFormula.ArchimedeanTensorTraceDetection
import Langlands.TraceFormula.SplitArchimedeanSmoothingTests
import Langlands.TraceFormula.MatchedAdelicArchimedeanSmoothing
import Langlands.TraceFormula.MatchedAdelicArchimedeanConvolution
import Langlands.Representation.RankinSelberg.GeneralLinearUnimodularity
import Langlands.Group.GL.LeviCentralQuotientMeasure
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Positive archimedean tests and positive integrated operators

For a bounded operator `T` on a Hilbert space, the Library's `operatorTrace` of every positive
power of `T† T` is a nonnegative real number, and it is nonzero when `T` is a nonzero trace-class
operator. Here `operatorTrace` is the totalized sum of the diagonal coefficients in a fixed
Hilbert basis, which is `0` when that family is not summable; it agrees with the usual (finite)
operator trace of the traced power `(T† T)^(k+1)` whenever that power is trace class, for
instance when `T` is trace class. For an
isometric representation and an inversion-invariant measure, the weight `x ↦ conj (b x⁻¹)` gives
the adjoint of the integrated operator of `b`. At the infinite places of a number field, local
tests `b_a` give positive local tests `b_a^♯ ⋆ b_a`, and the tensor of their convolution powers
acts as a power of `T† T`, `T` the integrated operator of the tensor of the `b_a`. In a cyclic
extension unramified at infinity these lower tests occur in matched pairs of products of
infinite-place convolutions. See the paired Markdown.
-/

noncomputable section

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open Langlands.Global hiding InfinitePlace
open Langlands.Global.ArchimedeanGL Langlands.Archimedean Langlands.BaseChange Langlands.Hecke
open Langlands.Global.AdelicFunctoriality
open scoped NumberField.LiesOver
open scoped InnerProductSpace ComplexConjugate CompactlySupported ContDiff Manifold
open scoped Matrix.Norms.Operator

namespace Langlands.TraceFormula

universe u uG uH

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2048
set_option maxHeartbeats 1900000

section Operator

variable {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every positive power of `T† T` is `W† W` for some bounded operator `W`. -/
theorem exists_star_mul_self_pow_eq (T : H →L[ℂ] H) (k : ℕ) :
    ∃ W : H →L[ℂ] H, (star T * T) ^ (k + 1) = star W * W := by
  have hP : IsSelfAdjoint (star T * T) := IsSelfAdjoint.star_mul_self T
  rcases Nat.even_or_odd (k + 1) with ⟨j, hj⟩ | ⟨j, hj⟩
  · refine ⟨(star T * T) ^ j, ?_⟩
    rw [(hP.pow j).star_eq, hj, pow_add]
  · refine ⟨T * (star T * T) ^ j, ?_⟩
    rw [star_mul, (hP.pow j).star_eq, hj, show 2 * j + 1 = j + 1 + j by ring, pow_add, pow_add,
      pow_one]
    simp only [mul_assoc]

/-- The diagonal coefficients of `W† W` are the squared norms of the images under `W`. -/
theorem inner_star_mul_self_apply (W : H →L[ℂ] H) (x : H) :
    ⟪x, (star W * W) x⟫_ℂ = ((‖W x‖ ^ 2 : ℝ) : ℂ) := by
  rw [ContinuousLinearMap.star_eq_adjoint, mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- A bounded operator whose `W† W` vanishes is zero. -/
theorem eq_zero_of_star_mul_self_eq_zero (W : H →L[ℂ] H) (h : star W * W = 0) : W = 0 := by
  ext x
  have hx := inner_star_mul_self_apply W x
  rw [h, zero_apply, inner_zero_right] at hx
  have h2 : ‖W x‖ ^ 2 = 0 := by exact_mod_cast hx.symm
  simpa using h2

/-- Positive powers of `T† T` vanish only when `T` does. -/
theorem star_mul_self_pow_ne_zero (T : H →L[ℂ] H) (hT : T ≠ 0) :
    ∀ k : ℕ, (star T * T) ^ (k + 1) ≠ 0 := by
  have hP : IsSelfAdjoint (star T * T) := IsSelfAdjoint.star_mul_self T
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.even_or_odd (k + 1) with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hW : (star T * T) ^ j = 0 := by
        apply eq_zero_of_star_mul_self_eq_zero
        rw [(hP.pow j).star_eq, ← pow_add, ← hj, hk]
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := Nat.exists_eq_succ_of_ne_zero (by
        rintro rfl
        rw [pow_zero] at hW
        apply hT
        ext x
        have := congrArg (fun A : H →L[ℂ] H => A (T x)) hW
        simpa using this)
      exact ih i (by omega) hW
    · have hW : T * (star T * T) ^ j = 0 := by
        apply eq_zero_of_star_mul_self_eq_zero
        rw [star_mul, (hP.pow j).star_eq]
        have h' : (star T * T) ^ (k + 1) =
            (star T * T) ^ j * star T * (T * (star T * T) ^ j) := by
          rw [hj, show 2 * j + 1 = j + 1 + j by ring, pow_add, pow_add, pow_one]
          simp only [mul_assoc]
        rw [← h', hk]
      rcases Nat.eq_zero_or_pos j with hj0 | hj0
      · subst hj0
        exact hT (by simpa using hW)
      · have hP' : (star T * T) ^ (j + 1) = 0 := by
          rw [pow_succ', mul_assoc, hW, mul_zero]
        exact ih j (by omega) hP'

/-- The Library's `operatorTrace` of a positive power of `T† T` is a nonnegative real number.
This is a statement about the totalized diagonal sum in the fixed Hilbert basis, which is `0`
when the diagonal family is not summable (for instance for the identity of an
infinite-dimensional space). It agrees with the usual finite trace of `(T† T)^(k+1)` whenever
this power is trace class; trace class of `T` suffices for that, but is not necessary. -/
theorem operatorTrace_star_mul_self_pow_nonneg (T : H →L[ℂ] H) (k : ℕ) :
    ∃ x : ℝ, 0 ≤ x ∧ operatorTrace ((star T * T) ^ (k + 1)) = x := by
  obtain ⟨W, hW⟩ := exists_star_mul_self_pow_eq T k
  rw [hW]
  unfold operatorTrace traceIn
  set b := Classical.choose (Classical.choose_spec (exists_hilbertBasis ℂ H))
  refine ⟨∑' i, ‖W (b i)‖ ^ 2, tsum_nonneg fun i => sq_nonneg _, ?_⟩
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun i => inner_star_mul_self_apply W (b i)

/-- If `T` is a nonzero trace-class operator, every positive power of `T† T` has nonzero
trace. -/
theorem operatorTrace_star_mul_self_pow_ne_zero (T : H →L[ℂ] H) (hT : IsTraceClass T)
    (hne : T ≠ 0) (k : ℕ) : operatorTrace ((star T * T) ^ (k + 1)) ≠ 0 := by
  obtain ⟨W, hW⟩ := exists_star_mul_self_pow_eq T k
  have hPk := star_mul_self_pow_ne_zero T hne k
  have hWne : W ≠ 0 := by
    rintro rfl
    exact hPk (by rw [hW, mul_zero])
  have hTC : IsTraceClass ((star T * T) ^ (k + 1)) := by
    rw [pow_succ]
    exact isTraceClass_postcomp _ _ (isTraceClass_postcomp T (star T) hT)
  rw [hW] at hTC ⊢
  set b := Classical.choose (Classical.choose_spec (exists_hilbertBasis ℂ H)) with hb
  have hbasis := operatorTraceBasis H (star W * W) _ b hTC
  have hdiag (i : _) : ⟪b i, (star W * W) (b i)⟫_ℂ = ((‖W (b i)‖ ^ 2 : ℝ) : ℂ) :=
    inner_star_mul_self_apply W (b i)
  have hsum : Summable fun i => ‖W (b i)‖ ^ 2 := by
    refine hbasis.1.congr fun i => ?_
    rw [hdiag, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  intro h0
  have htr : operatorTrace (star W * W) = ((∑' i, ‖W (b i)‖ ^ 2 : ℝ) : ℂ) := by
    rw [hbasis.2, traceIn, Complex.ofReal_tsum]
    exact tsum_congr hdiag
  rw [htr, Complex.ofReal_eq_zero] at h0
  have hz : ∀ i, ‖W (b i)‖ ^ 2 = 0 := by
    have h1 := hsum.hasSum
    rw [h0] at h1
    exact congrFun ((hasSum_zero_iff_of_nonneg fun i => sq_nonneg _).mp h1)
  apply hWne
  have hdense : Dense (Submodule.span ℂ (Set.range b) : Set H) := by
    exact Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span
  refine ContinuousLinearMap.ext_on hdense ?_
  rintro _ ⟨i, rfl⟩
  have := hz i
  simpa using this

end Operator

section Integrated

variable {G : Type uG} [Group G] [MeasurableSpace G] [MeasurableInv G]
  {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (μ : Measure G) [μ.IsInvInvariant] (π : G →* (H →L[ℂ] H))
  (hn : ∀ (g : G) (x : H), ‖π g x‖ = ‖x‖)
  (hm : ∀ x : H, AEStronglyMeasurable (fun g => π g x) μ)

/-- For an isometric representation and an inversion-invariant measure, conjugate inversion
of the weight gives the adjoint of the integrated operator. -/
theorem integratedIsometricAction_conjInv (f : G → ℂ) (hf : Integrable f μ)
    (hf' : Integrable (fun g => conj (f g⁻¹)) μ) :
    integratedIsometricAction μ π hn hm (fun g => conj (f g⁻¹)) hf' =
      (integratedIsometricAction μ π hn hm f hf).adjoint := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  have hx := isometricActionIntegrand_integrable μ π hn hm (fun g => conj (f g⁻¹)) hf' x
  have hy := isometricActionIntegrand_integrable μ π hn hm f hf y
  change ⟪∫ g, conj (f g⁻¹) • π g x ∂μ, y⟫_ℂ = ⟪x, ∫ g, f g • π g y ∂μ⟫_ℂ
  rw [← inner_conj_symm, ← integral_inner hx y, ← integral_inner hy x, ← integral_conj]
  have hinv := MeasureTheory.integral_inv_eq_self (fun g => ⟪x, f g • π g y⟫_ℂ) μ
  rw [← hinv]
  congr 1
  funext g
  rw [inner_smul_right, inner_smul_right, inner_map_inv_eq π hn g x y, map_mul,
    Complex.conj_conj, inner_conj_symm]

end Integrated

private local instance positivityLocalMeasurable {R : Type*} [CommRing R] [TopologicalSpace R]
    (k : ℕ) : MeasurableSpace (GeneralLinear k R) := borel _
private local instance positivityLocalBorel {R : Type*} [CommRing R] [TopologicalSpace R]
    (k : ℕ) : BorelSpace (GeneralLinear k R) := ⟨rfl⟩

private local instance positivityLocalLC {F : Type u} [Field F] (a : InfinitePlace F) (k : ℕ) :
    LocallyCompactSpace (GeneralLinear k a.Completion) := by
  let : LocallyCompactSpace (Matrix (Fin k) (Fin k) a.Completion) :=
    inferInstanceAs (LocallyCompactSpace (Fin k → Fin k → a.Completion))
  infer_instance

private local instance positivityLocalSC {F : Type u} [Field F] (a : InfinitePlace F) (k : ℕ) :
    SecondCountableTopology (GeneralLinear k a.Completion) := by
  let : SecondCountableTopology a.Completion := infiniteCompletion_secondCountableTopology F a
  let : SecondCountableTopology (Matrix (Fin k) (Fin k) a.Completion) :=
    inferInstanceAs (SecondCountableTopology (Fin k → Fin k → a.Completion))
  let : SecondCountableTopology (Matrix (Fin k) (Fin k) a.Completion)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isInducing_embedProduct.secondCountableTopology

section ChartSmoothness

private theorem contMDiff_conjInv_comp {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {G : Type*} [Group G] [TopologicalSpace G] (e : Aˣ ≃ₜ* G) (f : G → ℂ)
    (hf : ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, ℂ) ∞ (f ∘ e)) :
    ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, ℂ) ∞ ((fun x => conj (f x⁻¹)) ∘ e) := by
  have h : ((fun x => conj (f x⁻¹)) ∘ e) =
      (RCLike.conjCLE : ℂ ≃L[ℝ] ℂ) ∘ ((f ∘ e) ∘ fun x : Aˣ => x⁻¹) := by
    funext x
    simp [map_inv]
  rw [h]
  exact (RCLike.conjCLE : ℂ ≃L[ℝ] ℂ).contDiff.contMDiff.comp (hf.comp contMDiff_id.inv)

end ChartSmoothness

section LocalTests

variable {F : Type u} [Field F] (a : InfinitePlace F) (n : ℕ)

/-- The conjugate of a local test composed with inversion, `x ↦ conj (b x⁻¹)`. -/
def infiniteConjInvTest (b : C_c(GeneralLinear n a.Completion, ℂ)) :
    C_c(GeneralLinear n a.Completion, ℂ) :=
  ⟨⟨fun x => conj (b x⁻¹), Complex.continuous_conj.comp (b.continuous.comp continuous_inv)⟩,
    (b.hasCompactSupport.comp_homeomorph (Homeomorph.inv _)).comp_left (map_zero _)⟩

@[simp] theorem infiniteConjInvTest_apply (b : C_c(GeneralLinear n a.Completion, ℂ))
    (x : GeneralLinear n a.Completion) : infiniteConjInvTest a n b x = conj (b x⁻¹) := rfl

private theorem convolutionIntegral_eq_splitFiber (μ : Measure (GeneralLinear n a.Completion))
    [μ.IsHaarMeasure] (b c : C_c(GeneralLinear n a.Completion, ℂ)) :
    convolutionIntegral μ b c = splitFiberConvolution μ ![(b : GeneralLinear n a.Completion → ℂ), c] := by
  funext y
  rw [splitFiberConvolution_succ μ _ (fun i => by fin_cases i <;> simp <;> exact map_continuous _)
    (fun i => by fin_cases i <;> simp [b.hasCompactSupport, c.hasCompactSupport]) y]
  congr 1
  funext z
  rw [splitFiberConvolution_zero]
  rfl

/-- The convolution of two local tests as a compactly supported continuous function. -/
def infiniteCompactConvolution (μ : Measure (GeneralLinear n a.Completion)) [μ.IsHaarMeasure]
    (b c : C_c(GeneralLinear n a.Completion, ℂ)) : C_c(GeneralLinear n a.Completion, ℂ) :=
  let h := splitFiberConvolution_continuous_hasCompactSupport μ
    ![(b : GeneralLinear n a.Completion → ℂ), c]
    (fun i => by fin_cases i <;> simp <;> exact map_continuous _)
    (fun i => by fin_cases i <;> simp [b.hasCompactSupport, c.hasCompactSupport])
  ⟨⟨convolutionIntegral μ b c, (convolutionIntegral_eq_splitFiber a n μ b c).symm ▸ h.1⟩,
    show HasCompactSupport (convolutionIntegral μ b c) from
      (convolutionIntegral_eq_splitFiber a n μ b c).symm ▸ h.2⟩

@[simp] theorem infiniteCompactConvolution_apply (μ : Measure (GeneralLinear n a.Completion))
    [μ.IsHaarMeasure] (b c : C_c(GeneralLinear n a.Completion, ℂ))
    (x : GeneralLinear n a.Completion) :
    infiniteCompactConvolution a n μ b c x = convolutionIntegral μ b c x := rfl

/-- Conjugate inversion preserves smoothness in the completion chart. -/
theorem isSmoothInfiniteLocalTest_conjInv (b : C_c(GeneralLinear n a.Completion, ℂ))
    (hb : IsSmoothInfiniteLocalTest a b) :
    IsSmoothInfiniteLocalTest a (infiniteConjInvTest a n b) := by
  constructor
  · intro hr
    let e := generalLinearRingEquiv (n := n) (ringEquivRealOfIsReal hr).symm
      (isometryEquivRealOfIsReal hr).symm.continuous (isometryEquivRealOfIsReal hr).continuous
    change ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) 𝓘(ℝ, ℂ) ∞
      ((fun x => conj (b x⁻¹)) ∘ e)
    exact contMDiff_conjInv_comp e b (hb.1 hr)
  · intro hc
    let e := generalLinearRingEquiv (n := n) (ringEquivComplexOfIsComplex hc).symm
      (isometryEquivComplexOfIsComplex hc).symm.continuous
      (isometryEquivComplexOfIsComplex hc).continuous
    change ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) 𝓘(ℝ, ℂ) ∞
      ((fun x => conj (b x⁻¹)) ∘ e)
    exact contMDiff_conjInv_comp e b (hb.2 hc)

/-- Convolution of smooth local tests is smooth. -/
theorem isSmoothInfiniteLocalTest_infiniteCompactConvolution
    (μ : Measure (GeneralLinear n a.Completion)) [μ.IsHaarMeasure]
    (b c : C_c(GeneralLinear n a.Completion, ℂ))
    (hb : IsSmoothInfiniteLocalTest a b) (hc : IsSmoothInfiniteLocalTest a c) :
    IsSmoothInfiniteLocalTest a (infiniteCompactConvolution a n μ b c) :=
  isSmoothInfiniteLocalTest_convolution a n μ b c hb hc

/-- A constant multiple of a smooth local test is smooth. -/
theorem isSmoothInfiniteLocalTest_const_smul (c : ℂ) (b : C_c(GeneralLinear n a.Completion, ℂ))
    (hb : IsSmoothInfiniteLocalTest a b) : IsSmoothInfiniteLocalTest a (c • b) := by
  have hc : ContDiff ℝ ∞ fun z : ℂ => c * z := contDiff_const.mul contDiff_id
  exact ⟨fun hr => hc.contMDiff.comp (hb.1 hr), fun hr => hc.contMDiff.comp (hb.2 hr)⟩

/-- Every Haar measure on the general linear group of an infinite completion is invariant under
inversion. -/
theorem isInvInvariant_infiniteLocalHaar (μ : Measure (GeneralLinear n a.Completion))
    [μ.IsHaarMeasure] : μ.IsInvInvariant := by
  let G := GeneralLinear n a.Completion
  have hscalar (c : (a.Completion)ˣ) :
      Measure.modularCharacter (Matrix.GeneralLinearGroup.scalar (Fin n) c) = 1 := by
    let g : G := Matrix.GeneralLinearGroup.scalar (Fin n) c
    have he : (fun x : G => x * g) = fun x => g * x :=
      funext fun x => (Matrix.GeneralLinearGroup.scalar_commute c x).symm
    have hmap : Measure.map (fun x : G => x * g) μ = μ := by
      rw [he, map_mul_left_eq_self]
    have hfactor (ν : Measure G) [ν.IsHaarMeasure] (hν : ν = μ) :
        ν.haarScalarFactor μ = 1 := by
      subst ν
      exact Measure.haarScalarFactor_self μ
    change Measure.modularCharacterFun g = 1
    rw [Measure.modularCharacterFun_eq_haarScalarFactor μ]
    exact hfactor _ hmap
  have hR : μ.IsMulRightInvariant := ⟨fun g => by
    have h : Measure.modularCharacterFun g = 1 :=
      Langlands.RankinSelberg.GeneralLinearUnimodularity.character_eq_one
        Measure.modularCharacter hscalar g
    rw [Measure.isMulLeftInvariant_eq_smul (Measure.map (fun x : G => x * g) μ) μ,
      ← Measure.modularCharacterFun_eq_haarScalarFactor, h, one_smul]⟩
  exact Langlands.isInvInvariant_of_isMulRightInvariant μ

end LocalTests

section Tensor

variable (F : Type u) [Field F] [NumberField F] (n : ℕ)
  (m : ∀ a : InfinitePlace F, Measure (GeneralLinear n a.Completion))

set_option hygiene false in
local notation "G∞" => InfiniteAdelicGL F n
set_option hygiene false in
local notation "mInf" => infiniteAdelicProductHaar F n m
set_option hygiene false in
local notation "test" => archimedeanTensorTest F n
set_option hygiene false in
local notation "coords" => infiniteAdelicGLCoordinates F n

/-- The tensor of the conjugate inversions of local tests is the conjugate inversion of the
tensor. -/
theorem archimedeanTensorTest_conjInv (b : ∀ a, C_c(GeneralLinear n a.Completion, ℂ)) (x : G∞) :
    test (fun a => infiniteConjInvTest a n (b a)) x = conj (test b x⁻¹) := by
  change (∏ a, conj (b a (coords x a)⁻¹)) = conj (∏ a, b a (coords x⁻¹ a))
  rw [map_prod, map_inv]
  rfl

/-- The tensor of local compact convolutions is the convolution of the tensors for the product
Haar measure. -/
theorem archimedeanTensorTest_compactConvolution [∀ a, (m a).IsHaarMeasure]
    (b c : ∀ a, C_c(GeneralLinear n a.Completion, ℂ)) :
    (test (fun a => infiniteCompactConvolution a n (m a) (b a) (c a)) : G∞ → ℂ) =
      convolutionIntegral mInf (test b) (test c) := by
  funext x
  rw [convolution_archimedeanTensorPair F n m]
  rfl

/-- The product of local Haar measures on the infinite adelic group is invariant under
inversion. -/
theorem isInvInvariant_infiniteAdelicProductHaar [∀ a, (m a).IsHaarMeasure] :
    (mInf).IsInvInvariant := by
  let : ∀ a, (m a).IsInvInvariant := fun a => isInvInvariant_infiniteLocalHaar a n (m a)
  let e := (infiniteAdelicGLCoordinates F n).symm
  refine ⟨?_⟩
  change Measure.map Inv.inv ((Measure.pi m).map e) = (Measure.pi m).map e
  have hem : Measurable (e : (∀ a : InfinitePlace F, GL (Fin n) a.Completion) → G∞) :=
    (map_continuous e).measurable
  rw [Measure.map_map continuous_inv.measurable hem]
  have he : ((Inv.inv : G∞ → G∞) ∘ e) = e ∘ Inv.inv := funext fun x => (map_inv e x).symm
  rw [he, ← Measure.map_map hem continuous_inv.measurable, Measure.map_inv_eq_self]

variable [∀ a, (m a).IsHaarMeasure]
  {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (σ : G∞ →* (H →L[ℂ] H)) (hσn : ∀ g x, ‖σ g x‖ = ‖x‖)
  (hσm : ∀ x, AEStronglyMeasurable (fun g => σ g x) mInf)

/-- For the tensor of the local positive tests `b_a^♯ ⋆ b_a`, with `b_a^♯(x) = conj (b_a x⁻¹)`,
the integrated operator of the tensor of the `(k + 1)`-fold local convolution powers is
`(T† T)^(k + 1)`, where `T` is the integrated operator of the tensor of the `b_a`. -/
theorem integratedIsometricAction_archimedeanPositivePower
    (b : ∀ a, C_c(GeneralLinear n a.Completion, ℂ)) (k : ℕ) (hb : Integrable (test b) mInf)
    (hk : Integrable (test fun a => infiniteCompactConvolutionPower a n (m a)
      (infiniteCompactConvolution a n (m a) (infiniteConjInvTest a n (b a)) (b a)) k) mInf) :
    integratedIsometricAction mInf σ hσn hσm _ hk =
      (star (integratedIsometricAction mInf σ hσn hσm _ hb) *
        integratedIsometricAction mInf σ hσn hσm _ hb) ^ (k + 1) := by
  let : (mInf).IsHaarMeasure := isHaarMeasure_infiniteAdelicProductHaar F n m
  let : SecondCountableTopology G∞ := ArchimedeanUnitary.infiniteGL_secondCountableTopology F n
  let : (mInf).IsInvInvariant := isInvInvariant_infiniteAdelicProductHaar F n m
  let f := fun a => infiniteCompactConvolution a n (m a) (infiniteConjInvTest a n (b a)) (b a)
  have hint (φ : C_c(G∞, ℂ)) : Integrable φ mInf :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  let B (φ : C_c(G∞, ℂ)) := integratedIsometricAction mInf σ hσn hσm φ (hint φ)
  have hpow (j : ℕ) :
      B (test fun a => infiniteCompactConvolutionPower a n (m a) (f a) j) = B (test f) ^ (j + 1) := by
    induction j with
    | zero =>
      rw [zero_add, pow_one]
      apply integratedIsometricAction_congr
      refine congrArg (fun b => ⇑(archimedeanTensorTest F n b)) (funext fun a => ?_)
      ext x
      exact congrFun (positiveConvolutionPower_zero (m a) (f a : GeneralLinear n a.Completion → ℂ)) x
    | succ j ih =>
      obtain ⟨hI, hE⟩ := integratedActionConvolution G∞ H mInf σ hσn hσm (test f)
        (test fun a => infiniteCompactConvolutionPower a n (m a) (f a) j) (hint _) (hint _)
      have hc := convolution_archimedeanTensorTest F n m f j
      calc
        _ = integratedIsometricAction mInf σ hσn hσm _ hI :=
          integratedIsometricAction_congr _ _ _ _ hc.symm _ _
        _ = B (test f) ∘L B (test fun a => infiniteCompactConvolutionPower a n (m a) (f a) j) := hE
        _ = B (test f) * B (test f) ^ (j + 1) := by rw [ih]; rfl
        _ = B (test f) ^ (j + 1 + 1) := (pow_succ' _ _).symm
  let b' := fun a => infiniteConjInvTest a n (b a)
  have hconj : (test b' : G∞ → ℂ) = fun g => conj (test b g⁻¹) :=
    funext fun x => archimedeanTensorTest_conjInv F n b x
  have hadj : B (test b') = (integratedIsometricAction mInf σ hσn hσm _ hb).adjoint := by
    rw [← integratedIsometricAction_conjInv mInf σ hσn hσm (test b) hb (hconj ▸ hint _)]
    exact integratedIsometricAction_congr _ _ _ _ hconj _ _
  obtain ⟨hI, hE⟩ := integratedActionConvolution G∞ H mInf σ hσn hσm (test b') (test b)
    (hint _) hb
  have hf : B (test f) = star (integratedIsometricAction mInf σ hσn hσm _ hb) *
      integratedIsometricAction mInf σ hσn hσm _ hb := by
    calc
      _ = integratedIsometricAction mInf σ hσn hσm _ hI :=
        integratedIsometricAction_congr _ _ _ _ (archimedeanTensorTest_compactConvolution F n m b' b) _ _
      _ = B (test b') ∘L integratedIsometricAction mInf σ hσn hσm _ hb := hE
      _ = _ := by rw [hadj, ContinuousLinearMap.star_eq_adjoint]; rfl
  rw [← hf]
  exact hpow k

end Tensor

section Matching

variable (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] (n : ℕ)

set_option hygiene false in
local notation "E∞" => fun a : InfinitePlace K => LocalBaseChangeAlgebra K L (.inl a)

private local instance positivityBaseField (a : InfinitePlace K) :
    Field (placeCompletion K (.inl a)) :=
  inferInstanceAs (Field a.Completion)
private local instance positivityBaseDivisionRing (a : InfinitePlace K) :
    IsTopologicalDivisionRing (placeCompletion K (.inl a)) :=
  inferInstanceAs (IsTopologicalDivisionRing a.Completion)
private local instance positivityWeilAlgebra (a : InfinitePlace K) :
    Algebra a.Completion (E∞ a) :=
  LocalBaseChangeAlgebra.algebra K L (.inl a)

private def placeAboveSection {D : InfinitePlace L → Type*}
    (x : ∀ (a : InfinitePlace K) (q : InfinitePlacesAbove L a), D q.1)
    (w : InfinitePlace L) : D w :=
  x (w.comap (algebraMap K L)) ⟨w, ⟨rfl⟩⟩

omit [NumberField K] [FiniteDimensional K L] in
private theorem placeAboveSection_apply {D : InfinitePlace L → Type*}
    (x : ∀ (a : InfinitePlace K) (q : InfinitePlacesAbove L a), D q.1)
    (a : InfinitePlace K) (q : InfinitePlacesAbove L a) : placeAboveSection K L x q.1 = x a q := by
  rcases q with ⟨w, hw⟩
  let := hw
  have h := InfinitePlace.LiesOver.comap_eq w a
  subst a
  rfl

variable [IsUnramifiedAtInfinitePlaces K L]

omit [NumberField K] [FiniteDimensional K L] in
/-- Pulled back to a completion above, the convolution of two local tests is the convolution of
the pulled-back tests for any Haar measure there, after rescaling the left test by a constant. -/
theorem exists_infiniteUpperTest_compactConvolution (a : InfinitePlace K)
    (q : InfinitePlacesAbove L a) (μ : Measure (GeneralLinear n a.Completion)) [μ.IsHaarMeasure]
    (ν : Measure (GeneralLinear n q.1.Completion)) [ν.IsHaarMeasure]
    (g h : C_c(GeneralLinear n a.Completion, ℂ)) :
    ∃ c : ℂ, convolutionIntegral ν (c • infiniteUpperTest K L a n g q)
        (infiniteUpperTest K L a n h q) =
      infiniteUpperTest K L a n (infiniteCompactConvolution a n μ g h) q := by
  let E := (infiniteUnramifiedGL a q.1 (NumberField.InfinitePlace.isUnramified K q.1) n).symm
  let ρ := μ.map E.symm
  let : ρ.IsHaarMeasure := E.symm.isHaarMeasure_map μ
  have hρE : ρ.map E = μ := MeasurableEquiv.map_map_symm E.toHomeomorph.toMeasurableEquiv
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : NNReal, ρ = c₀ • ν := ⟨_, Measure.isMulLeftInvariant_eq_smul ρ ν⟩
  refine ⟨((c₀ : ℝ) : ℂ), ?_⟩
  funext x
  calc
    _ = ((c₀ : ℝ) : ℂ) * convolutionIntegral ν (g ∘ E) (h ∘ E) x := by
      unfold convolutionIntegral
      rw [← integral_const_mul]
      congr 1
      funext y
      change (((c₀ : ℝ) : ℂ) * g (E y)) * h (E (y⁻¹ * x)) = _
      rw [mul_assoc]
      rfl
    _ = convolutionIntegral ρ (g ∘ E) (h ∘ E) x := by
      rw [hc₀]
      unfold convolutionIntegral
      rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
    _ = convolutionIntegral (ρ.map E) g h (E x) :=
      convolutionIntegral_comp_continuousMulEquiv E ρ g h x
    _ = _ := by
      rw [hρE]
      rfl

/-- In a cyclic extension of degree `k + 2` unramified at infinity, for smooth local tests
`g_a`, `h_a` with convolutions `f_a = g_a ⋆ h_a`, there is a matched pair of products of
infinite-place convolutions whose lower value at `a` is the `(k + 2)`-fold convolution power of
`f_a`. -/
theorem exists_matchedArchimedeanConvolutionPower (σ : L ≃ₐ[K] L) (k : ℕ)
    (mF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
    (mL : ∀ w : InfinitePlace L, Measure (GeneralLinear n w.Completion))
    [∀ a, (mF a).IsHaarMeasure] [∀ w, (mL w).IsHaarMeasure]
    (hσ : IsCyclicAlgebra σ (k + 2))
    (g h : ∀ a, C_c(GeneralLinear n a.Completion, ℂ))
    (hg : ∀ a, IsSmoothInfiniteLocalTest a (g a)) (hh : ∀ a, IsSmoothInfiniteLocalTest a (h a)) :
    ∃ A : MatchedAdelicArchimedeanConvolution K L n σ (k + 2) mF mL,
      ∀ a, (A.lower a).value = infiniteCompactConvolutionPower a n (mF a)
        (infiniteCompactConvolution a n (mF a) (g a) (h a)) (k + 1) := by
  let f a := infiniteCompactConvolution a n (mF a) (g a) (h a)
  have hf (a : InfinitePlace K) : IsSmoothInfiniteLocalTest a (f a) :=
    isSmoothInfiniteLocalTest_infiniteCompactConvolution a n (mF a) _ _ (hg a) (hh a)
  choose μE hE ν hν hprod hk using fun a =>
    splitArchimedeanSmoothingTests K L a n σ (k + 1) (mF a) (f a) hσ (hf a)
  choose c hc using fun a (q : InfinitePlacesAbove L a) =>
    exists_infiniteUpperTest_compactConvolution K L n a q (mF a) (mL q.1) (g a) (h a)
  let lowerConv (a : InfinitePlace K) : SmoothInfiniteLocalConvolution a n (mF a) :=
    { leftTest := f a
      rightTest := infiniteCompactConvolutionPower a n (mF a) (f a) k
      value := infiniteCompactConvolutionPower a n (mF a) (f a) (k + 1)
      left_smooth := hf a
      right_smooth :=
        isSmoothInfiniteLocalTest_infiniteCompactConvolutionPower a n (mF a) (f a) (hf a) k
      value_smooth :=
        isSmoothInfiniteLocalTest_infiniteCompactConvolutionPower a n (mF a) (f a) (hf a) (k + 1)
      convolution := (positiveConvolutionPower_succ (mF a) (f a).continuous
        (f a).hasCompactSupport k).symm }
  let upperConv (a : InfinitePlace K) (q : InfinitePlacesAbove L a) :
      SmoothInfiniteLocalConvolution q.1 n (mL q.1) :=
    { leftTest := c a q • infiniteUpperTest K L a n (g a) q
      rightTest := infiniteUpperTest K L a n (h a) q
      value := infiniteUpperTest K L a n (f a) q
      left_smooth := isSmoothInfiniteLocalTest_const_smul q.1 n _ _
        (isSmoothInfiniteLocalTest_unramified a q.1
          (NumberField.InfinitePlace.isUnramified K q.1) n (hg a))
      right_smooth := isSmoothInfiniteLocalTest_unramified a q.1
        (NumberField.InfinitePlace.isUnramified K q.1) n (hh a)
      value_smooth := isSmoothInfiniteLocalTest_unramified a q.1
        (NumberField.InfinitePlace.isUnramified K q.1) n (hf a)
      convolution := hc a q }
  let upper := placeAboveSection K L (D := fun w => SmoothInfiniteLocalConvolution w n (mL w))
    upperConv
  have hupper (a : InfinitePlace K) (q : InfinitePlacesAbove L a) : upper q.1 = upperConv a q :=
    placeAboveSection_apply K L (D := fun w => SmoothInfiniteLocalConvolution w n (mL w))
      upperConv a q
  refine ⟨⟨μE, hE, lowerConv, upper, fun a => ?_⟩, fun a => rfl⟩
  have key : ∀ (φ₁ φ₂ : GeneralLinear n (E∞ a) → ℂ) (f₁ f₂ : GeneralLinear n a.Completion → ℂ),
      φ₁ = φ₂ → f₁ = f₂ → AreConcordant (localGalois K L σ (.inl a)) (k + 2) (mF a) (μE a) φ₁ f₁ →
        AreConcordant (localGalois K L σ (.inl a)) (k + 2) (mF a) (μE a) φ₂ f₂ := by
    rintro _ _ _ _ rfl rfl h
    exact h
  refine key _ _ _ _ ?_ ?_ (hk a 0).2.2
  · funext x
    refine Finset.prod_congr rfl fun q _ => ?_
    rw [hupper a q]
    exact congrFun (positiveConvolutionPower_zero (ν a q)
      (infiniteUpperTest K L a n (f a) q : GeneralLinear n q.1.Completion → ℂ)) _
  · exact positiveConvolutionPower_zero (mF a) _

/-- In a cyclic extension of degree `k + 2` unramified at infinity, for smooth local tests `b_a`
there is a matched pair of products of infinite-place convolutions whose lower test acts, for every
isometric representation of the infinite adelic group, as `(T† T)^(k + 2)`, where `T` is the
integrated operator of the tensor of the `b_a`. -/
theorem exists_matchedArchimedeanPositivePower (σ : L ≃ₐ[K] L) (k : ℕ)
    (mF : ∀ a : InfinitePlace K, Measure (GeneralLinear n a.Completion))
    (mL : ∀ w : InfinitePlace L, Measure (GeneralLinear n w.Completion))
    [∀ a, (mF a).IsHaarMeasure] [∀ w, (mL w).IsHaarMeasure]
    (hσ : IsCyclicAlgebra σ (k + 2))
    (b : ∀ a, C_c(GeneralLinear n a.Completion, ℂ)) (hb : ∀ a, IsSmoothInfiniteLocalTest a (b a))
    (hbI : Integrable (archimedeanTensorTest K n b) (infiniteAdelicProductHaar K n mF)) :
    ∃ A : MatchedAdelicArchimedeanConvolution K L n σ (k + 2) mF mL,
      ∃ hA : Integrable (archimedeanConvolutionValue K n mF A.lower : InfiniteAdelicGL K n → ℂ)
        (infiniteAdelicProductHaar K n mF),
      ∀ {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (τ : InfiniteAdelicGL K n →* (H →L[ℂ] H)) (hτn : ∀ g x, ‖τ g x‖ = ‖x‖)
        (hτm : ∀ x, AEStronglyMeasurable (fun g => τ g x) (infiniteAdelicProductHaar K n mF)),
        integratedIsometricAction _ τ hτn hτm _ hA =
          (star (integratedIsometricAction _ τ hτn hτm _ hbI) *
            integratedIsometricAction _ τ hτn hτm _ hbI) ^ (k + 1 + 1) := by
  let : (infiniteAdelicProductHaar K n mF).IsHaarMeasure := isHaarMeasure_infiniteAdelicProductHaar K n mF
  obtain ⟨A, hA⟩ := exists_matchedArchimedeanConvolutionPower K L n σ k mF mL hσ
    (fun a => infiniteConjInvTest a n (b a)) b
    (fun a => isSmoothInfiniteLocalTest_conjInv a n (b a) (hb a)) hb
  let f a := infiniteCompactConvolution a n (mF a) (infiniteConjInvTest a n (b a)) (b a)
  have hval : archimedeanConvolutionValue K n mF A.lower =
      archimedeanTensorTest K n
        (fun a => infiniteCompactConvolutionPower a n (mF a) (f a) (k + 1)) :=
    congrArg (archimedeanTensorTest K n) (funext hA)
  have hint (φ : C_c(InfiniteAdelicGL K n, ℂ)) : Integrable φ (infiniteAdelicProductHaar K n mF) :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  refine ⟨A, hint _, fun τ hτn hτm => ?_⟩
  rw [integratedIsometricAction_congr _ _ _ _ (congrArg DFunLike.coe hval) (hint _) (hint _)]
  exact integratedIsometricAction_archimedeanPositivePower K n mF τ hτn hτm b (k + 1) hbI (hint _)

end Matching

end Langlands.TraceFormula
