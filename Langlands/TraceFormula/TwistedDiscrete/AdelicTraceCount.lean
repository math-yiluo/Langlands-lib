import Langlands.TraceFormula.TwistedDiscrete.FrameTraceCount
import Langlands.TraceFormula.TwistedDiscrete.FrameKernels
import Langlands.Global.AdelicArchimedeanKernelLift

/-! # Counting discrete eigenrows in a subspace with trace-class convolutions -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Set Metric
open scoped CategoryTheory.MonObj CompactlySupported Manifold ContDiff ENNReal NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicGardingApproximation
open Langlands.GroupScheme Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace
open Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  (hG : IsConnectedReductive G)
local notation "H" => AdelicGroupPoints F G
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "Hf" => FiniteAdelicGroupPoints F G
local notation "μ" => canonicalMeasure F G
local notation "dg" => (Measure.haar : Measure H)
local notation "E" => Lp ℂ 2 μ
local notation "π₀" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "dm" => (Measure.haar : Measure M)
local notation "I∞" => 𝓘(ℝ, smoothModel F d)

/-- The ordinary integrated action restricts to a trace-class operator on the
closed subspace for every smooth compactly supported adelic test. -/
def HasTraceClassTests (S : Submodule ℂ E) : Prop :=
  ∃ hS : IsClosed (S : Set E), letI : CompleteSpace S := hS.completeSpace_coe
    ∀ f : H → ℂ, IsAdelicTestFunction F G f → ∃ T : S →L[ℂ] S, IsTraceClass T ∧
      ∀ y : S, (T y : E) = ∫ g, f g • π₀ g (y : E) ∂dg

/-- A polynomial bound on discrete eigenrows lying in a given subspace. -/
def EigenrowBoundOn (hs : SmoothOfRelativeDimension d G.X.hom) (Y : Fin n → smoothModel F d)
    (ρ : Representation ℂ H E) (U : OpenSubgroup Hf) (S : Submodule ℂ E) (C : ℝ) (b : ℕ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∀ (I : Type) [Fintype I] (e : I → E), Orthonormal ℂ e →
    (∀ i, e i ∈ S) → (∀ i, ∃ s : ℂ, ‖s‖ ≤ R ∧ e i ∈ discreteEigenblock hs Y ρ U s) →
    (Fintype.card I : ℝ) ≤ C * R ^ b


variable {hG} {ρ : Representation ℂ (AdelicGroupPoints F G) (Lp ℂ 2 (canonicalMeasure F G))}
  {U : OpenSubgroup (FiniteAdelicGroupPoints F G)} {S : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))}

private theorem half_le_re_inner_of_move {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {y z : V} (hy : ‖y‖ = 1) (h : ‖z - y‖ ≤ 1 / 2) : 1 / 2 ≤ (⟪y, z⟫_ℂ).re := by
  have hb := (Complex.re_le_norm _).trans (norm_inner_le_norm y (y - z))
  rw [inner_sub_right, Complex.sub_re, inner_self_eq_norm_sq_to_K, hy,
    RCLike.ofReal_one, one_pow, Complex.one_re, one_mul, norm_sub_rev] at hb
  linarith

/-- A trace-class estimate for ordinary tests suffices also for a twisted spectrum
when the actions agree on the norm-one subgroup. -/
theorem AgreesOnNormOne.exists_eigenrowBoundOn (ha : AgreesOnNormOne hG ρ)
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (hU : IsCompact (U : Set Hf))
    (hs : SmoothOfRelativeDimension d G.X.hom)
    (hX : let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v;
      Submodule.span ℝ (Set.range X) = ⊤) (ht : HasTraceClassTests hG S) :
    ∃ (C : ℝ) (b : ℕ), 0 ≤ C ∧ EigenrowBoundOn hs (normOneTangent hs hG ∘ X) ρ U S C b := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  obtain ⟨hS, htest⟩ := ht
  let : CompleteSpace S := hS.completeSpace_coe
  choose c hc using fun i => exists_directionalFlow hs (X i)
  have hsc : ∀ i, ContMDiff 𝓘(ℝ) I∞ ∞ (c i) := fun i => (hc i).1
  obtain ⟨ε, hε, hεn, hb⟩ := exists_smoothFrameTests dm hsc (fun i => (hc i).2.1) X
    (fun i => (hc i).2.2.2) hX (show 0 < 1 / (2 * ((n : ℝ) + 1)) by positivity)
  let P (y : S) := ∀ k ∈ U, π₀ (ofFinite F G k) (y : E) = y
  let Low (R : ℝ) (y : S) := ∃ s : ℂ, ‖s‖ ≤ R ∧
    (y : E) ∈ discreteEigenblock hs (normOneTangent hs hG ∘ X) ρ U s
  let D (y : S) (a : M) := ⟪(y : E), π₀ (ofInfinite F G a) (y : E)⟫_ℂ
  have hcπ (y : S) : Continuous fun a : M => π₀ (ofInfinite F G a) (y : E) :=
    (continuous_canonicalL2RightAction_orbit hG (y : E)).comp (ofInfinite F G).continuous
  have hD (y : S) : Continuous (D y) := continuous_const.inner (hcπ y)
  have htr (f : ManifoldTestFunction I∞ M) : ∃ T : S →L[ℂ] S, IsTraceClass T ∧
      ∀ y, P y → ⟪y, T y⟫_ℂ = ∫ a, (f : M → ℂ) a * D y a ∂dm := by
    have hf := liftArchimedeanKernel_isTestFunction hs U.toSubgroup U.isOpen hU
      (f : M → ℂ) f.hasCompactSupport f.contMDiff
    obtain ⟨T, hT, he⟩ := htest _ hf
    refine ⟨T, hT, fun y hy => ?_⟩
    have hl := integral_liftArchimedeanKernel (canonicalL2BoundedRightAction hG) U.toSubgroup
      U.isOpen hU (f : M → ℂ) f.contMDiff.continuous f.hasCompactSupport (y : E)
      (continuous_canonicalL2RightAction_orbit hG _) hy
    have hi : Integrable (fun a => (f : M → ℂ) a • π₀ (ofInfinite F G a) (y : E)) dm :=
      (f.contMDiff.continuous.smul (hcπ y)).integrable_of_hasCompactSupport
        f.hasCompactSupport.smul_right
    change ⟪(y : E), (T y : E)⟫_ℂ = _
    rw [(he y).trans hl]
    refine (integral_inner (𝕜 := ℂ) hi (y : E)).symm.trans (integral_congr_ae ?_)
    exact Eventually.of_forall fun a => inner_smul_right _ _ _
  have hpos (R : ℝ) (hR : 1 ≤ R) (y : S) (_ : P y) (hl : Low R y) (hy : ‖y‖ = 1)
      (a : M) (ha' : a ∈ frameBox c (ε * R⁻¹)) : 1 / 2 ≤ (D y a).re := by
    obtain ⟨s, hsR, hy'⟩ := hl
    have hm : ofInfinite F G a ∈ levelBox U (frameBox c (ε * R⁻¹)) := by
      change infinite F G (ofInfinite F G a) ∈ _ ∧ finite F G (ofInfinite F G a) ∈ U
      rw [infinite_ofInfinite, finite_ofInfinite]
      exact ⟨ha', U.one_mem⟩
    have hp := zero_lt_one.trans_le hR
    apply half_le_re_inner_of_move (y := (y : E)) (z := π₀ (ofInfinite F G a) (y : E)) hy
    refine (ha.frameBall_le hρ hU hy hsR hy' (levelBox_frameBox_subset hc U _ hm)).trans ?_
    calc
      _ ≤ R * (n * (ε * R⁻¹)) := mul_le_mul_of_nonneg_right
        (Real.sqrt_le_self_iff.mpr (Or.inr hR)) (by positivity)
      _ = n * ε := by field_simp
      _ ≤ 1 / 2 := by
        have h := (le_div_iff₀ (by positivity)).mp hεn
        linarith
  obtain ⟨C, b, hC, hcount⟩ := hb.polynomialBound P Low D hD htr hpos
  refine ⟨C, b, hC, ?_⟩
  intro R hR I _ e he hes hel
  let v : I → S := fun i => ⟨e i, hes i⟩
  refine hcount R hR I v ⟨he.1, he.2⟩ (fun i k hk => ?_) hel
  obtain ⟨s, _, h⟩ := hel i
  have hk' : ofFinite F G k ∈ finiteLevel U := ⟨k, hk, rfl⟩
  have hn := compactSubgroup_le_normOneSubgroup F G (finiteLevel U) (finiteLevel_compact hU) hk'
  exact (ha _ hn (e i)).symm.trans (h.1.2 _ hk')

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
