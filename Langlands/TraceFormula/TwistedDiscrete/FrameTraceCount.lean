import Langlands.TraceFormula.TwistedDiscrete.SmoothFrameTests
import Langlands.TraceFormula.TwistedDiscrete.DiagonalTestBound

/-! # Counting orthonormal systems by smooth tests on short products -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Set Metric Filter MeasureTheory
open scoped ContDiff Manifold Topology NNReal ENNReal

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {H : Type*} [Group H] {n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [ChartedSpace E H] [LieGroup 𝓘(ℝ, E) ∞ H]
  {c : Fin n → ℝ → H}
local notation "I₀" => 𝓘(ℝ, E)
variable [T2Space H]
  [MeasurableSpace H] [BorelSpace H]
open TopologicalSpace Langlands.Analysis.ManifoldTestFunction
open scoped Distributions
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped InnerProductSpace

variable {μ : Measure H} [IsLocallyFiniteMeasure μ]

/-- Integration of a chart test against a continuous coefficient, as a continuous
linear functional on the fixed compact test space. -/
def chartDiagonal (Q : Compacts E)
    (hQ : (Q : Set E) ⊆ (extChartAt I₀ (1 : H)).target) {d : H → ℂ} (hd : Continuous d) :
    𝓓_{Q}(E, ℂ) →L[ℂ] ℂ := by
  let F := ofChartTest I₀ (1 : H) Q hQ
  let K := (extChartAt I₀ (1 : H)).symm '' (Q : Set E)
  have hK : IsCompact K := isCompact_chartTestSupport I₀ (1 : H) Q hQ
  have hi (f : 𝓓_{Q}(E, ℂ)) : Integrable (fun g => (F f : H → ℂ) g * d g) μ :=
    ((F f).contMDiff.continuous.mul hd).integrable_of_hasCompactSupport
      (F f).hasCompactSupport.mul_right
  refine ContDiffMapSupportedIn.mkCLMtoNormedSpace ℂ
    (fun f => ∫ g, (F f : H → ℂ) g * d g ∂μ) ?_ ?_ ?_
  · intro f k
    rw [← integral_add (hi f) (hi k), map_add]
    simp only [Submodule.coe_add, Pi.add_apply, add_mul]
  · intro z f
    rw [map_smul, ← integral_smul]
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_mul_assoc]
  · obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
    refine ⟨{0}, |B| * μ.real K, by positivity, fun f => ?_⟩
    have hs (g : H) (hg : g ∉ K) : (F f : H → ℂ) g * d g = 0 := by
      rw [image_eq_zero_of_notMem_tsupport (show g ∉ tsupport (F f : H → ℂ) from
        fun h => hg (tsupport_ofChartTest_subset I₀ (1 : H) Q hQ f h)), zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs, Finset.sup_singleton,
      mul_comm, ← mul_assoc]
    apply norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
    intro g hg
    rw [norm_mul]
    refine mul_le_mul ?_ ((hB g hg).trans (le_abs_self _)) (norm_nonneg _) (apply_nonneg _ _)
    dsimp only [F]
    rw [ofChartTest_apply]
    by_cases hx : g ∈ (extChartAt I₀ (1 : H)).source
    · rw [indicator_of_mem hx, Function.comp_apply]
      exact ContDiffMapSupportedIn.norm_apply_le_seminorm ℂ
    · rw [indicator_of_notMem hx, norm_zero]
      exact apply_nonneg _ _

theorem chartDiagonal_apply (Q : Compacts E)
    (hQ : (Q : Set E) ⊆ (extChartAt I₀ (1 : H)).target) {d : H → ℂ} (hd : Continuous d)
    (f : 𝓓_{Q}(E, ℂ)) : chartDiagonal (μ := μ) Q hQ hd f =
      ∫ g, (ofChartTest I₀ (1 : H) Q hQ f : H → ℂ) g * d g ∂μ := rfl

omit [Group H] in
private theorem half_mass_le_diagonal {f d : H → ℂ} {S K : Set H}
    (hi : Integrable (fun g => f g * d g) μ)
    (hf : ∀ g, ∃ t : ℝ, 0 ≤ t ∧ f g = (t : ℂ)) (hs : Function.support f ⊆ S)
    (hK : IsCompact K) (h1 : ∀ g ∈ K, f g = 1) (hd : ∀ g ∈ S, 1 / 2 ≤ (d g).re) :
    μ.real K / 2 ≤ (∫ g, f g * d g ∂μ).re := by
  have hpos (g : H) : 0 ≤ (f g * d g).re := by
    by_cases h : f g = 0
    · simp [h]
    obtain ⟨t, ht, he⟩ := hf g
    rw [he, Complex.re_ofReal_mul]
    exact mul_nonneg ht (le_trans (by norm_num) (hd g (hs h)))
  calc
    _ = ∫ _ in K, (1 / 2 : ℝ) ∂μ := by rw [setIntegral_const, smul_eq_mul]; ring
    _ ≤ ∫ g in K, (f g * d g).re ∂μ := by
      refine setIntegral_mono_on (integrableOn_const hK.measure_lt_top.ne) hi.re.integrableOn
        hK.measurableSet fun g hg => ?_
      rw [h1 g hg, one_mul]
      exact hd g (hs (show f g ≠ 0 by rw [h1 g hg]; exact one_ne_zero))
    _ ≤ ∫ g, (f g * d g).re ∂μ := setIntegral_le_integral hi.re (Eventually.of_forall hpos)
    _ = _ := integral_re hi

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Polynomial counting for orthonormal families detected by coefficients on short
products. Only pointwise trace class of the smooth tests is required. -/
theorem HasSmoothFrameTests.polynomialBound {ε : ℝ} (h : HasSmoothFrameTests (E := E) μ c ε)
    (P : V → Prop) (Low : ℝ → V → Prop) (d : V → H → ℂ) (hd : ∀ y, Continuous (d y))
    (htr : ∀ f : ManifoldTestFunction I₀ H, ∃ T : V →L[ℂ] V, IsTraceClass T ∧
      ∀ y, P y → ⟪y, T y⟫_ℂ = ∫ g, (f : H → ℂ) g * d y g ∂μ)
    (hpos : ∀ R : ℝ, 1 ≤ R → ∀ y, P y → Low R y → ‖y‖ = 1 →
      ∀ g ∈ frameBox c (ε * R⁻¹), 1 / 2 ≤ (d y g).re) :
    ∃ (C : ℝ) (b : ℕ), 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ (I : Type) [Fintype I] (e : I → V),
      Orthonormal ℂ e → (∀ i, P (e i)) → (∀ i, Low R (e i)) →
      (Fintype.card I : ℝ) ≤ C * R ^ b := by
  obtain ⟨Q, hQ, C, hC, ht⟩ := h
  let D (y : V) := chartDiagonal (μ := μ) Q hQ (hd y)
  have hD (y : V) (f : 𝓓_{Q}(E, ℂ)) : D y f =
      ∫ g, (ofChartTest I₀ (1 : H) Q hQ f : H → ℂ) g * d y g ∂μ :=
    chartDiagonal_apply Q hQ (hd y) f
  have hdiag : HasTraceDiagonals P D := by
    intro f
    obtain ⟨T, hT, he⟩ := htr (ofChartTest I₀ (1 : H) Q hQ f)
    exact ⟨T, hT, fun y hy => (hD y f).trans (he y hy).symm⟩
  apply hdiag.polynomialBound Low (c := C / 2) (by positivity) (Module.finrank ℝ E)
  intro m
  obtain ⟨B, hB, hb⟩ := ht m
  refine ⟨B, m, hB, fun R hR => ?_⟩
  obtain ⟨f, hf, hnonneg, hs, K, hK, hmass, h1⟩ := hb R hR
  refine ⟨f, hf, fun y hy hlow hu => ?_⟩
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  rw [hD]
  apply le_trans (div_le_div_of_nonneg_right hmass (by norm_num : (0 : ℝ) ≤ 2))
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine half_mass_le_diagonal ?_ hnonneg hs hK h1 (hpos R hR y hy hlow hu)
  let F := ofChartTest I₀ (1 : H) Q hQ f
  exact (F.contMDiff.continuous.mul (hd y)).integrable_of_hasCompactSupport
    F.hasCompactSupport.mul_right

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
