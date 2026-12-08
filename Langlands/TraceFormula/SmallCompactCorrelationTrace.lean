import Langlands.TraceFormula.CompactCorrelationTrace

/-! # Trace detection by small compact correlation kernels -/

noncomputable section

open MeasureTheory Topology
open scoped CompactlySupported InnerProductSpace

namespace Langlands.TraceFormula

open Langlands.Analysis Langlands.Analysis.OperatorIdeals

universe uG uP uV

set_option autoImplicit false

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {V : Type uV} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (π : G →* (V →L[ℂ] V)) (hn : ∀ g x, ‖π g x‖ = ‖x‖)
  (hπ : ∀ x : V, Continuous (fun g => π g x))

set_option hygiene false in local notation "A[" μ "," f "," hf "]" =>
  integratedIsometricAction μ π hn (fun x => (hπ x).aestronglyMeasurable) f hf

/-- In a nonzero strongly continuous unitary representation, any trace-class
average of compact autocorrelations has strictly positive trace if a kernel slice
is real, nonnegative, positive at identity and vanishes outside a suitable identity
neighborhood. The neighborhood depends just on the representation. -/
def SmallCompactCorrelationTraceStatement : Prop :=
  Nontrivial V →
  ∃ W ∈ 𝓝 (1 : G),
    ∀ (μ : Measure G) [μ.IsHaarMeasure] [SFinite μ]
      {P : Type uP} [TopologicalSpace P] [T2Space P] [MeasurableSpace P] [BorelSpace P]
      (ν : Measure P) [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure] [SFinite ν]
      (F : C_c(P × G, ℂ)) (p : P),
    (∀ g, 0 ≤ (F (p, g)).re ∧ (F (p, g)).im = 0) →
    0 < (F (p, (1 : G))).re → (∀ g ∉ W, F (p, g) = 0) →
    ∀ (f : G → ℂ) (hf : Integrable f μ) (s : ℝ), 0 < s →
    (∀ g, f g = (s : ℂ) * compactAverageCorrelation μ ν F g) →
    IsTraceClass A[μ, f, hf] → ∃ t : ℝ, 0 < t ∧ operatorTrace A[μ, f, hf] = (t : ℂ)

set_option maxHeartbeats 2200000 in
theorem smallCompactCorrelationTrace :
    SmallCompactCorrelationTraceStatement π hn hπ := by
  intro hV
  let : Nontrivial V := hV
  obtain ⟨I, b, -⟩ := exists_hilbertBasis ℂ V
  obtain ⟨y, hy⟩ := exists_ne (0 : V)
  have hI : ∃ i : I, b.repr y i ≠ 0 := by
    by_contra! h
    apply hy
    apply b.repr.injective
    rw [map_zero]
    exact lp.ext (funext h)
  obtain ⟨i, -⟩ := hI
  let x := b i
  let c : G → ℂ := fun g => ⟪x, π g x⟫_ℂ
  have hc : Continuous c := continuous_const.inner (hπ x)
  have hc₁ : (c 1).re = 1 := by
    simp only [c, map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K,
      x, b.orthonormal.norm_eq_one i, one_pow, Complex.one_re]
  let W := {g | 0 < (c g).re}
  have hOpen : IsOpen W := isOpen_lt continuous_const (Complex.continuous_re.comp hc)
  have hW : W ∈ 𝓝 (1 : G) := hOpen.mem_nhds (by
    change 0 < (c 1).re
    rw [hc₁]
    exact zero_lt_one)
  refine ⟨W, hW, ?_⟩
  intro μ _ _ P _ _ _ _ ν _ _ _ F p hF hF₁ hSupp f hf s hs hEq htc
  let β : G → ℂ := fun g => F (p, g)
  have hβ : Continuous β := F.continuous.comp (continuous_const.prodMk continuous_id)
  have hβS : HasCompactSupport β := by
    refine HasCompactSupport.of_support_subset_isCompact
      (F.hasCompactSupport.image continuous_snd) ?_
    intro g hg
    exact ⟨(p, g), subset_tsupport _ hg, rfl⟩
  have hv : Integrable (fun g => β g • π g x) μ :=
    (hβ.smul (hπ x)).integrable_of_hasCompactSupport hβS.smul_right
  have hβc : Continuous (fun g => β g * c g) := hβ.mul hc
  have hβcS : HasCompactSupport (fun g => β g * c g) := hβS.mul_right
  have hRe (g : G) : (β g * c g).re = (β g).re * (c g).re := by
    simp [Complex.mul_re, β, (hF g).2]
  have hNonnegative (g : G) : 0 ≤ (β g * c g).re := by
    by_cases hg : g ∈ W
    · rw [hRe]
      exact mul_nonneg (hF g).1 (le_of_lt hg)
    · simp [β, hSupp g hg]
  have hPositive : 0 < ∫ g, (β g * c g).re ∂μ := by
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (x := (1 : G)) (Complex.continuous_re.comp hβc)
      (hβcS.comp_left (g := Complex.re) rfl) hNonnegative
    exact (by rw [hRe, hc₁, mul_one]; exact hF₁ : 0 < (β 1 * c 1).re).ne'
  have hDetect : (∫ g, F (p, g) • π g (b i) ∂μ) ≠ 0 := by
    intro hz
    have he : (∫ g, β g * c g ∂μ) = ⟪x, ∫ g, β g • π g x ∂μ⟫_ℂ := by
      simpa only [inner_smul_right, c] using (integral_inner (𝕜 := ℂ) hv x)
    have hReal : (∫ g, (β g * c g).re ∂μ) = (∫ g, β g * c g ∂μ).re :=
      integral_re (hβc.integrable_of_hasCompactSupport hβcS)
    rw [hReal, he, show (∫ g, β g • π g x ∂μ) = 0 from hz, inner_zero_right,
      Complex.zero_re] at hPositive
    exact (lt_irrefl 0 hPositive)
  let a := compactAverageCorrelation μ ν F
  have ha : Integrable a μ := a.continuous.integrable_of_hasCompactSupport a.hasCompactSupport
  have hScale : A[μ, f, hf] = (s : ℂ) • A[μ, a, ha] := by
    ext z : 1
    simp only [integratedIsometricAction_apply, smul_apply]
    simp_rw [hEq, mul_smul]
    exact integral_smul _ _
  have hta : IsTraceClass A[μ, a, ha] := by
    have h := isTraceClass_smul ((s : ℂ)⁻¹) _ htc
    rwa [hScale, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs.ne'), one_smul] at h
  obtain ⟨t, ht, htr⟩ := compactCorrelationTrace μ ν π hn hπ F hta b i p hDetect
  refine ⟨s * t, mul_pos hs ht, ?_⟩
  rw [hScale, operatorTrace_smul _ _ hta, htr, Complex.ofReal_mul]

end Langlands.TraceFormula
