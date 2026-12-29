import Langlands.TraceFormula.TwistedDiscrete.FrequencyMoments
import Langlands.TraceFormula.TwistedDiscrete.GlobalWeightedCharacter

/-! # Joint rapid decay and absolute moments for spectral traces -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

open MeasureTheory Langlands.Analysis.OperatorIdeals
open scoped FourierTransform ContDiff

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

universe u v w

variable {J : Type u} {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
  [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]

/-- The constants in pointwise polynomial decay can be summed over labels at
each fixed order. -/
structure RapidTraces (t : J → A → ℂ) : Prop where
  measurable : ∀ j, AEStronglyMeasurable (t j) volume
  decay : ∀ n : ℕ, ∃ c : J → ℝ, Summable c ∧ (∀ j, 0 ≤ c j) ∧
    ∀ j p, ‖t j p‖ ≤ c j * ((1 + ‖p‖) ^ n)⁻¹

variable {t : J → A → ℂ}

theorem SpectralRows.Bound.rapidTraces {E : J → Type v} [∀ j, NormedAddCommGroup (E j)]
    [∀ j, InnerProductSpace ℂ (E j)] [∀ j, CompleteSpace (E j)]
    {R : SpectralRows.{u,v,w} E} {T : ∀ j, A → E j →L[ℂ] E j} {g : A → ℝ}
    (h : R.Bound T g) (hg : RapidMajorant g) :
    RapidTraces (fun j p => operatorTrace (T j p)) := by
  refine ⟨h.estimate.1, fun n => ?_⟩
  obtain ⟨C, hC, hb⟩ := hg.decay n
  have hw (j : J) : 0 ≤ ∑' i, R.weight j i := tsum_nonneg (R.nonneg j)
  refine ⟨_, R.labels.mul_right C, fun j => mul_nonneg (hw j) hC, fun j p => ?_⟩
  obtain ⟨s, b, -⟩ := h.estimate.2.1 j p
  obtain ⟨h₁, h₂, -⟩ := (traceNormBounds.{v,v,0,0,0} (E j) s b (T j p)).1 (h.estimate.2.1 j p)
  refine (h₁.trans (h₂.trans (h.pointwise j p s b))).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb p) (hw j)

namespace RapidTraces

/-- Keep summable decay constants when taking a finite weighted virtual sum. -/
theorem weighted {I : Type*} [Fintype I] {r : I → J → A → ℂ} (ht : RapidTraces t)
    (hr : ∀ i, RapidTraces (r i)) (a : I → ℂ) :
    RapidTraces (fun j p => t j p + ∑ i, a i * r i j p) := by
  refine ⟨fun j => (ht.measurable j).add (Finset.aestronglyMeasurable_fun_sum _
    fun i _ => aestronglyMeasurable_const.mul ((hr i).measurable j)), fun n => ?_⟩
  obtain ⟨c, hc, hn, h⟩ := ht.decay n
  choose d hd hd₀ hb using fun i => (hr i).decay n
  refine ⟨fun j => c j + ∑ i, ‖a i‖ * d i j,
    hc.add (summable_sum (s := Finset.univ) fun i _ => (hd i).mul_left _),
    fun j => add_nonneg (hn j) (Finset.sum_nonneg fun i _ => mul_nonneg (norm_nonneg _) (hd₀ i j)),
    fun j p => ?_⟩
  rw [add_mul, Finset.sum_mul]
  refine (norm_add_le _ _).trans (add_le_add (h j p) ((norm_sum_le _ _).trans ?_))
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb i j p) (norm_nonneg _)

theorem majorant (ht : RapidTraces t) (j : J) : RapidMajorant (fun p => ‖t j p‖) := by
  refine ⟨(ht.measurable j).norm, fun _ => norm_nonneg _, fun n => ?_⟩
  obtain ⟨c, -, h, hb⟩ := ht.decay n
  exact ⟨c j, h j, hb j⟩

theorem rapidDecay (ht : RapidTraces t) (j : J) :
    GlobalWeightedCharacter.RapidDecay volume (t j) := by
  refine ⟨ht.measurable j, fun n => ?_⟩
  obtain ⟨c, -, -, hb⟩ := ht.decay n
  refine ⟨c j, Filter.Eventually.of_forall fun p => ?_⟩
  rw [mul_comm, ← le_div_iff₀ (by positivity), div_eq_mul_inv]
  exact hb j p

/-- Every polynomial moment has summable integrals over the full label set. -/
theorem summable_moments (ht : RapidTraces t) (k : ℕ) :
    Summable (fun j => ∫ p, ‖p‖ ^ k * ‖t j p‖) := by
  let n := Module.finrank ℝ A + 1
  obtain ⟨c, hc, hn, hb⟩ := ht.decay (k + n)
  have hi : Integrable (fun p : A => ((1 + ‖p‖) ^ n)⁻¹) := by
    have hdim : (Module.finrank ℝ A : ℝ) < n := by exact_mod_cast Nat.lt_succ_self _
    refine (integrable_one_add_norm hdim).congr (ae_of_all _ fun p => ?_)
    simp only [Real.rpow_neg (show 0 ≤ 1 + ‖p‖ by positivity), Real.rpow_natCast]
  refine (hc.mul_right (∫ p : A, ((1 + ‖p‖) ^ n)⁻¹)).of_nonneg_of_le
    (fun j => integral_nonneg fun p => by positivity) fun j => ?_
  rw [← integral_const_mul]
  apply integral_mono ((ht.majorant j).moment k) (hi.const_mul _)
  intro p
  calc
    _ ≤ (1 + ‖p‖) ^ k * (c j * ((1 + ‖p‖) ^ (k + n))⁻¹) :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg p) (by linarith) _) (hb j p)
        (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; field_simp

theorem absolute (ht : RapidTraces t) : AbsoluteTraces t := by
  refine ⟨fun j => (integrable_norm_iff (ht.measurable j)).mp (ht.majorant j).integrable, ?_⟩
  simpa only [pow_zero, one_mul] using ht.summable_moments 0

theorem contDiff_fourierInv (ht : RapidTraces t) (j : J) : ContDiff ℝ ∞ (𝓕⁻ (t j)) := by
  have h := Real.contDiff_fourier (f := t j) (N := ⊤)
    (fun k _ => (ht.majorant j).moment k)
  simp_rw [show (𝓕⁻ (t j)) = (𝓕 (t j)) ∘ Neg.neg from funext (Real.fourierInv_eq_fourier_neg _)]
  exact h.comp contDiff_id.neg

end RapidTraces
end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
