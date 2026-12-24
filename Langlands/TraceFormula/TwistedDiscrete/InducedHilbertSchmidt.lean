import Langlands.TraceFormula.TwistedDiscrete.LeviSectionConvolution
import Langlands.TraceFormula.TwistedDiscrete.HilbertSchmidtCount
import Langlands.Analysis.HilbertSchmidtIdealProof

/-! # Hilbert–Schmidt tests for the induced right action -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 150000
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj InnerProductSpace ComplexConjugate
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Analysis.OperatorIdeals Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic

variable {F : Type} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  {D : InductionData F G} (X : InducingParabolic D M)

local notation "A" => AdelicGroupPoints F G
local notation "dk" => compactHaarProbability F G D.K X.hK.isCompact
local notation "dg" => (Measure.haar : Measure A)
local notation "red" => X.r.isCompatible.levi.isConnectedReductive
local notation "Disc" => discreteSpectrum F M red
local notation "L²" => Lp ℂ 2 (canonicalMeasure F M)
attribute [local instance] compact_K second_K compact_either

/-- Matrix coefficients on pairs of inducing forms determine a bounded operator. -/
theorem ext_of_form_coefficients {S T : X.Space →L[ℂ] X.Space}
    (h : ∀ {φ ψ : A → ℂ} {x y : X.Space}, X.IsForm φ → X.IsForm ψ →
      X.Represents x φ → X.Represents y ψ → ⟪x, S y⟫_ℂ = ⟪x, T y⟫_ℂ) : S = T := by
  have hz (U : X.Space →L[ℂ] X.Space)
      (hu : ∀ {φ x}, X.IsForm φ → X.Represents x φ → U x = 0) (x : X.Space) : U x = 0 := by
    have hd := X.dense_of_inducing_forms U.ker (fun hφ hx => hu hφ hx)
    exact U.isClosed_ker.closure_subset_iff.mpr (Set.Subset.refl _) (hd x)
  apply sub_eq_zero.mp
  apply ContinuousLinearMap.ext
  apply hz (S - T)
  intro ψ y hψ hy
  let v := (S - T) y
  have hd : Dense ((innerSL ℂ v).ker : Set X.Space) := by
    apply X.dense_of_inducing_forms
    intro φ x hφ hx
    change ⟪v, x⟫_ℂ = 0
    apply (inner_eq_zero_symm (𝕜 := ℂ) (x := v) (y := x)).mpr
    change ⟪x, S y - T y⟫_ℂ = 0
    rw [inner_sub_right, h hφ hψ hx hy, sub_self]
  have hv : v ∈ (innerSL ℂ v).ker :=
    (innerSL ℂ v).isClosed_ker.closure_subset_iff.mpr (Set.Subset.refl _) (hd v)
  exact (inner_self_eq_zero (𝕜 := ℂ) (x := v)).mp hv

variable {ρ : Representation ℂ (AdelicGroupPoints F G) X.Space}

/-- The integrated right action at parameter zero with the ambient Haar measure. -/
def inducedTestOperator (hρ : X.IsRightAction ρ) (f : CompactTest F G) : X.Space →L[ℂ] X.Space :=
  integratedOperator dg (ρ := ρ) hρ.norm (fun x => (hρ.continuous x).aestronglyMeasurable)
    f.val f.integrable

theorem inducedTestOperator_apply (hρ : X.IsRightAction ρ) (f : CompactTest F G) (y : X.Space) :
    X.inducedTestOperator hρ f y = ∫ g, f.val g • ρ g y ∂dg :=
  integratedOperator_apply dg hρ.norm (fun x => (hρ.continuous x).aestronglyMeasurable) _ _ y

/-- Integrate the translated coefficient identity, moving the test inside the compact integral. -/
theorem inner_inducedTestOperator (hρ : X.IsRightAction ρ) (f : CompactTest F G)
    {φ ψ : A → ℂ} (hφ : X.IsForm φ) (hψ : X.IsForm ψ) (x y : X.Space) (c : ℂ)
    (hp : ∀ g, ⟪x, ρ g y⟫_ℂ = c * ∫ k : D.K,
      ⟪X.leviSection hφ k, X.leviAt hψ (k.val * g)⟫_ℂ ∂dk) :
    ⟪x, X.inducedTestOperator hρ f y⟫_ℂ = c * ∫ k : D.K,
      ⟪X.leviSection hφ k, X.leviConvolution hψ f k.val⟫_ℂ ∂dk := by
  let w := fun (g : A) (k : D.K) =>
    f.val g * ⟪X.leviSection hφ k, X.leviAt hψ (k.val * g)⟫_ℂ
  have hc : Continuous (Function.uncurry w) :=
    (f.property.1.1.comp continuous_fst).mul (((X.continuous_leviSection hφ).comp continuous_snd).inner
      ((X.continuous_leviAt hψ).comp ((continuous_subtype_val.comp continuous_snd).mul continuous_fst)))
  have hs : HasCompactSupport (Function.uncurry w) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (f.property.2.1.isCompact.prod (isCompact_univ (X := D.K)))
    rintro ⟨g, k⟩ h
    refine ⟨subset_tsupport _ ?_, Set.mem_univ _⟩
    exact fun hg => h (show w g k = 0 by simp [w, hg])
  have hi : Integrable (fun g => f.val g • ρ g y) dg :=
    (f.property.1.1.smul (hρ.continuous y)).integrable_of_hasCompactSupport
      (HasCompactSupport.smul_right (f' := fun g => ρ g y) f.property.2.1)
  have he (g : A) : ⟪x, f.val g • ρ g y⟫_ℂ = c * ∫ k : D.K, w g k ∂dk := by
    unfold w
    refine (inner_smul_right (𝕜 := ℂ) x (ρ g y) (f.val g)).trans ?_
    rw [hp, integral_const_mul, mul_left_comm]
  rw [inducedTestOperator_apply, ← integral_inner hi]
  simp only [he]
  rw [integral_const_mul, integral_integral_swap_of_hasCompactSupport (f := w) hc hs]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  have hk : Integrable (fun g => f.val g • X.leviAt hψ (k.val * g)) dg :=
    (f.property.1.1.smul ((X.continuous_leviAt hψ).comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
        (HasCompactSupport.smul_right
        (f' := fun g => X.leviAt hψ (k.val * g)) f.property.2.1)
  refine Eq.trans ?_ (integral_inner (𝕜 := ℂ) hk (X.leviSection hφ k))
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  exact (inner_smul_right (𝕜 := ℂ) (X.leviSection hφ k) (X.leviAt hψ (k.val * g)) (f.val g)).symm

variable (hV : ∀ {φ : AdelicGroupPoints F G → ℂ}, ∀ hφ : X.IsForm φ, ∀ k : D.K, X.leviSection hφ k ∈
  discreteSpectrum F M X.r.isCompatible.levi.isConnectedReductive)

/-- On a discrete compact section, the compact kernel agrees almost everywhere
with the ambient convolution after inclusion in the full Levi quotient. -/
theorem kernel_section_ae (f : CompactTest F G) (T : C(D.K × D.K, Disc →L[ℂ] Disc))
    (hT : ∀ p (v : Disc), (T p v : L²) = X.parabolicKernelEntry 0 f p v)
    {ψ : A → ℂ} (hψ : X.IsForm ψ) :
    (fun k : D.K => ((continuousOperatorKernel dk T
      (ContinuousMap.toLp 2 dk ℂ (X.compactSection Disc hV hψ))) k : L²)) =ᵐ[dk]
      fun k => X.leviConvolution hψ f k.val := by
  let s := X.compactSection Disc hV hψ
  let u := ContinuousMap.toLp 2 dk ℂ s
  filter_upwards [continuousOperatorKernel_ae_apply dk T u] with k hk
  change ((continuousOperatorKernel dk T u k : Disc) : L²) = _
  rw [hk, X.leviConvolution_eq_kernel hψ f s (fun _ => rfl)]
  change (Disc).subtypeₗᵢ (∫ t : D.K, T (k, t) (u t) ∂dk) = _
  rw [← LinearIsometry.integral_comp_comm]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) («μ» := dk) (𝕜 := ℂ) s] with t ht
  change (T (k, t) (u t) : L²) = _
  change u t = s t at ht
  rw [ht, hT]

private theorem inner_kernel_section (f : CompactTest F G) (T : C(D.K × D.K, Disc →L[ℂ] Disc))
    (hT : ∀ p (v : Disc), (T p v : L²) = X.parabolicKernelEntry 0 f p v)
    {φ ψ : A → ℂ} (hφ : X.IsForm φ) (hψ : X.IsForm ψ) :
    ⟪ContinuousMap.toLp 2 dk ℂ (X.compactSection Disc hV hφ),
      continuousOperatorKernel dk T (ContinuousMap.toLp 2 dk ℂ (X.compactSection Disc hV hψ))⟫_ℂ =
    ∫ k : D.K, ⟪X.leviSection hφ k, X.leviConvolution hψ f k.val⟫_ℂ ∂dk := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) («μ» := dk) (𝕜 := ℂ) (X.compactSection Disc hV hφ),
    X.kernel_section_ae hV f T hT hψ] with k hk he
  rw [hk, ← he]
  rfl

private theorem inner_scaled_operator {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {C : ℝ} (hC : 0 < C) (U : H →L[ℂ] H) (x y : H) :
    ⟪(Real.sqrt C : ℂ) • x, U ((Real.sqrt C : ℂ) • y)⟫_ℂ = (C : ℂ) * ⟪x, U y⟫_ℂ := by
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
    ← Complex.ofReal_mul, Real.mul_self_sqrt hC.le]

private theorem compressed_pairing {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ℝ} (hC : 0 < C) (J : E →ₗᵢ[ℂ] H) (U : H →L[ℂ] H) {x y : E} {u v : H}
    (hx : J x = (Real.sqrt C : ℂ) • u) (hy : J y = (Real.sqrt C : ℂ) • v) :
    ⟪x, (J.toContinuousLinearMap.adjoint ∘L U ∘L J.toContinuousLinearMap) y⟫_ℂ =
      (C : ℂ) * ⟪u, U v⟫_ℂ := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.comp_apply]
  change ⟪J x, U (J y)⟫_ℂ = _
  rw [hx, hy, inner_scaled_operator hC]

set_option maxHeartbeats 4000000 in
include hV in
/-- If the Levi restrictions are discrete, the compact picture compresses the
parabolic kernel to the integrated right action. -/
theorem exists_kernel_compression (hρ : X.IsRightAction ρ) (f : CompactTest F G)
    (T : C(D.K × D.K, Disc →L[ℂ] Disc))
    (hT : ∀ p (v : Disc), (T p v : L²) = X.parabolicKernelEntry 0 f p v) :
    ∃ J : X.Space →ₗᵢ[ℂ] Lp Disc 2 dk, X.inducedTestOperator hρ f =
      J.toContinuousLinearMap.adjoint ∘L continuousOperatorKernel dk T ∘L J.toContinuousLinearMap := by
  refine (X.exists_compactPicture Disc hV).elim fun C h => ?_
  refine h.2.1.elim fun J hJ => ?_
  refine ⟨J, X.ext_of_form_coefficients ?_⟩
  intro φ ψ x y hφ hψ hx hy
  have hp' (g : A) : ⟪x, ρ g y⟫_ℂ = (C : ℂ) * ∫ k : D.K,
      ⟪X.leviSection hφ k, X.leviAt hψ (k.val * g)⟫_ℂ ∂dk := by
    simpa only [mul_one, leviAt_compact] using h.2.2 hφ hψ 1 g x (ρ g y)
      (by simpa only [mul_one] using hx) (hρ.translate hψ hy g)
  refine (X.inner_inducedTestOperator hρ f hφ hψ x y C hp').trans ?_
  symm
  refine (compressed_pairing h.1 J (continuousOperatorKernel dk T) (hJ hφ hx) (hJ hψ hy)).trans ?_
  exact congrArg ((C : ℂ) * ·) (X.inner_kernel_section hV f T hT hφ hψ)

/-- The Levi trace-class estimate implies Hilbert–Schmidt tests on the induced
space whenever the normalized compact sections lie in the Levi discrete spectrum. -/
theorem hasHilbertSchmidtTests_of_sections (hρ : X.IsRightAction ρ)
    (ht : CanonicalDiscreteTraceClass red)
    (hV : ∀ {φ : A → ℂ}, ∀ hφ : X.IsForm φ, ∀ k : D.K, X.leviSection hφ k ∈ Disc) :
    HasHilbertSchmidtTests ρ := by
  intro f
  obtain ⟨T, hHS, hT⟩ := X.exists_hilbertSchmidt_parabolicKernel ht 0 f
  obtain ⟨J, he⟩ := X.exists_kernel_compression hV hρ f T hT
  refine ⟨X.inducedTestOperator hρ f, ?_, X.inducedTestOperator_apply hρ f⟩
  rw [he]
  exact isHilbertSchmidt_postcomp _ _ (isHilbertSchmidt_precomp _ _ hHS)

end Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingParabolic
