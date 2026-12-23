import Langlands.TraceFormula.TwistedDiscrete.FrameBox
import Langlands.TraceFormula.TwistedDiscrete.RescaledBump
import Langlands.Analysis.ManifoldChartTests
import Batteries.Tactic.OpenPrivate

/-! # Smooth tests with controlled mass in short products -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Set Metric Filter MeasureTheory
open scoped ContDiff Manifold Topology NNReal ENNReal
open Langlands.Geometry.Manifold

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

variable {H : Type*} [Group H] {n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [ChartedSpace E H] [LieGroup 𝓘(ℝ, E) ∞ H]
  {c : Fin n → ℝ → H}
local notation "I₀" => 𝓘(ℝ, E)
variable [FiniteDimensional ℝ E] [T2Space H] [IsTopologicalGroup H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H]
local notation "D" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open TopologicalSpace Langlands.Analysis.ManifoldTestFunction
open scoped Distributions
open private frameProduct_zero frameProduct_surjective surj_ball from
  Langlands.TraceFormula.TwistedDiscrete.FrameBox

/-- On a single compact chart support, the tests are nonnegative, vanish outside
short products, and equal one on a set with a polynomial lower bound on its mass. -/
def HasSmoothFrameTests (μ : Measure H) (c : Fin n → ℝ → H) (ε : ℝ) : Prop :=
  ∃ (Q : Compacts E) (hQ : (Q : Set E) ⊆ (extChartAt I₀ (1 : H)).target),
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 1 ≤ R →
      ∃ f : 𝓓_{Q}(E, ℂ), (∀ k ≤ j, ∀ x ∈ (Q : Set E),
        ‖iteratedFDeriv ℝ k (f : E → ℂ) x‖ ≤ B * R ^ j) ∧
      let g := (ofChartTest I₀ (1 : H) Q hQ f : H → ℂ)
      (∀ a, ∃ t : ℝ, 0 ≤ t ∧ g a = (t : ℂ)) ∧
        Function.support g ⊆ frameBox c (ε * R⁻¹) ∧ ∃ K : Set H, IsCompact K ∧
        C ≤ R ^ Module.finrank ℝ E * μ.real K ∧ ∀ a ∈ K, g a = 1

/-- The chart can be fixed before specifying which derivatives are to be bounded. -/
theorem exists_smoothFrameTests (μ : Measure H) [μ.IsHaarMeasure]
    (hc : ∀ i, ContMDiff 𝓘(ℝ) I₀ ∞ (c i)) (h0 : ∀ i, c i 0 = 1) (X : Fin n → E)
    (hX : ∀ i, (mfderiv 𝓘(ℝ) I₀ (c i) 0 (1 : ℝ) : E) = X i)
    (hs : Submodule.span ℝ (Set.range X) = ⊤) {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ r ∧ HasSmoothFrameTests (E := E) μ c ε := by
  let L : E ≃L[ℝ] D := toEuclidean
  let e := extChartAt I₀ (1 : H)
  let ψ := e.symm ∘ L.symm
  let x₀ := L (e 1)
  let f := L ∘ (e ∘ frameProduct c)
  have hf : ContDiffAt ℝ ∞ (e ∘ frameProduct c) 0 := by
    have h := (contMDiffAt_iff_target.mp (contMDiff_frameProduct hc 0)).2
    rw [frameProduct_zero h0] at h
    exact h.contDiffAt
  have hfs : Function.Surjective (fderiv ℝ f 0) := by
    rw [show f = L ∘ (e ∘ frameProduct c) from rfl,
      fderiv_comp _ L.differentiable.differentiableAt (hf.differentiableAt (by simp)),
      L.fderiv]
    exact L.surjective.comp (frameProduct_surjective hc h0 X hX hs)
  have hW : frameProduct c ⁻¹' e.source ∈ 𝓝 0 :=
    (contMDiff_frameProduct hc).continuous.continuousAt.preimage_mem_nhds
      (by rw [frameProduct_zero h0]; exact extChartAt_source_mem_nhds _)
  obtain ⟨s, hs₀, a, ha, hsur⟩ := surj_ball (L.contDiff.contDiffAt.comp _ hf) hfs hW
  obtain ⟨R, hR, hRS, b, hb, hdom⟩ := exists_chartVolume_le_smul_haar (E := E) μ
  have hψ : ContinuousOn ψ (closedBall x₀ R) :=
    (continuousOn_extChartAt_symm (I := I₀) (1 : H)).comp L.symm.continuous.continuousOn hRS
  let ε := min r s
  have hε := lt_min hr hs₀
  let v := min R (a * ε)
  have hv : 0 < v := lt_min hR (mul_pos ha hε)
  let u := v / 2
  have hu : 0 < u := half_pos hv
  let β : ContDiffBump (0 : D) := ⟨u, v, hu, half_lt_self hv⟩
  let Q : Compacts E := ⟨L.symm '' closedBall x₀ v,
    (isCompact_closedBall _ _).image L.symm.continuous⟩
  have hQ : (Q : Set E) ⊆ e.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact hRS (closedBall_subset_closedBall (min_le_left _ _) hy)
  have hQ' (x : E) (hx : dist (L x) (L (e 1)) ≤ β.rOut) : x ∈ Q :=
    ⟨L x, hx, L.symm_apply_apply x⟩
  let V := volume.real (ball (0 : D) 1)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    (measure_ball_lt_top.ne)
  let m := Module.finrank ℝ E
  refine ⟨ε, hε, min_le_left _ _, Q, hQ, u ^ m * V / (b.toReal + 1), by positivity, fun j => ?_⟩
  obtain ⟨B, hB, hder⟩ := scaledBumpTest_bound L.toContinuousLinearMap (e 1) β hQ' j
  refine ⟨B, hB, fun T hT => ?_⟩
  have hp : 0 < T := zero_lt_one.trans_le hT
  let t := T⁻¹
  have ht : 0 < t := inv_pos.mpr hp
  have ht₁ : t ≤ 1 := inv_le_one_of_one_le₀ hT
  let w := scaledBumpTest L.toContinuousLinearMap (e 1) β hQ' hT
  let g := (ofChartTest I₀ (1 : H) Q hQ w : H → ℂ)
  have hg (z : H) : g z = e.source.indicator ((w : E → ℂ) ∘ e) z := rfl
  refine ⟨w, fun k hk x _ => hder T hT k hk x, ?_, ?_, ?_⟩
  · intro z
    change ∃ l : ℝ, 0 ≤ l ∧ g z = (l : ℂ)
    rw [hg]
    by_cases hz : z ∈ e.source
    · rw [indicator_of_mem hz]
      exact scaledBumpTest_nonneg L.toContinuousLinearMap (e 1) β hQ' hT _
    · rw [indicator_of_notMem hz]
      exact ⟨0, le_rfl, Complex.ofReal_zero.symm⟩
  · intro z hz
    change g z ≠ 0 at hz
    rw [hg] at hz
    have hsrc : z ∈ e.source := by
      by_contra h
      exact hz (indicator_of_notMem h _)
    rw [indicator_of_mem hsrc, Function.comp_apply] at hz
    have hxt : T * dist (L (e z)) x₀ < v := lt_of_not_ge fun h =>
      hz (scaledBumpTest_zero L.toContinuousLinearMap (e 1) β hQ' hT h)
    obtain ⟨hw, hcov⟩ := hsur (ε * t) (mul_pos hε ht)
      ((mul_le_of_le_one_right hε.le ht₁).trans (min_le_right _ _))
    have hf0 : f 0 = x₀ := by simp [f, x₀, frameProduct_zero h0]
    change closedBall (f 0) _ ⊆ f '' _ at hcov
    rw [hf0, ← mul_assoc] at hcov
    have hmem : L (e z) ∈ closedBall x₀ (a * ε * t) := by
      rw [mem_closedBall, show t = T⁻¹ from rfl, ← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
      exact hxt.le.trans (min_le_right _ _)
    obtain ⟨y, hy, heq⟩ := hcov hmem
    exact ⟨y, hy, e.injOn (hw hy) hsrc (L.injective heq)⟩
  let A := closedBall x₀ (u * t)
  have hA : A ⊆ closedBall x₀ R := closedBall_subset_closedBall
    ((mul_le_of_le_one_right hu.le ht₁).trans ((half_lt_self hv).le.trans (min_le_left _ _)))
  let K := ψ '' A
  have hK : IsCompact K := (isCompact_closedBall _ _).image_of_continuousOn (hψ.mono hA)
  refine ⟨K, hK, ?_, ?_⟩
  · let ν := (volume : Measure D).restrict (closedBall x₀ R)
    have hψm : AEMeasurable ψ ν := hψ.aemeasurable measurableSet_closedBall
    have hle : volume A ≤ b * μ K := by
      have hv : ν A = volume A := Measure.restrict_eq_self volume hA
      rw [← hv]
      exact (Measure.le_map_apply_image hψm A).trans (hdom K)
    have hl := ENNReal.toReal_mono (ENNReal.mul_ne_top hb hK.measure_lt_top.ne) hle
    rw [ENNReal.toReal_mul] at hl
    change volume.real (closedBall x₀ (u * t)) ≤ b.toReal * μ.real K at hl
    rw [Measure.addHaar_real_closedBall volume _ (mul_pos hu ht).le, finrank_euclideanSpace,
      Fintype.card_fin, mul_pow] at hl
    change u ^ m * V / (b.toReal + 1) ≤ T ^ m * μ.real K
    rw [← div_le_iff₀' (pow_pos hp m), div_eq_mul_inv, ← inv_pow]
    change u ^ m * V / (b.toReal + 1) * t ^ m ≤ μ.real K
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < b.toReal + 1)]
    calc
      _ = u ^ m * t ^ m * V := by ring
      _ ≤ b.toReal * μ.real K := hl
      _ ≤ μ.real K * (b.toReal + 1) := by nlinarith [measureReal_nonneg (μ := μ) (s := K)]
  · rintro _ ⟨y, hy, rfl⟩
    have hyt : L.symm y ∈ e.target := hRS (hA hy)
    change g (e.symm (L.symm y)) = 1
    rw [hg, indicator_of_mem (e.map_target hyt), Function.comp_apply, e.right_inv hyt]
    apply scaledBumpTest_one
    change T * dist (L (L.symm y)) x₀ ≤ u
    rw [L.apply_symm_apply, mul_comm, ← le_div_iff₀ hp, div_eq_mul_inv]
    exact hy

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
