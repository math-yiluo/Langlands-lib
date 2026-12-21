import Langlands.LinearAlgebra.GMFamilySplittingMeasures
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Weighted integrability under the splitting of spectral parameters -/

noncomputable section
set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Langlands.GMFamily
open scoped RealInnerProductSpace

namespace Langlands.TraceFormula.Ordinary.OutsideEstimate

section Weight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Analyticity on the unitary axis and absolute integrability after one polynomial weight. -/
def AnalyticEstimate (f : E → ℂ) : Prop :=
  AnalyticOnNhd ℝ f Set.univ ∧
    ∃ N : ℕ, Integrable (fun x => ‖f x‖ / (1 + ‖x‖) ^ N) Measure.addHaar

namespace AnalyticEstimate

variable {f g : E → ℂ}

theorem measurable (hf : AnalyticEstimate f) : Measurable f := hf.1.continuous.measurable

theorem weighted (hf : AnalyticEstimate f) (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ N : ℕ, ∀ n ≥ N, Integrable (fun x => ‖f x‖ / (1 + ‖x‖) ^ n) μ := by
  obtain ⟨N, hN⟩ := hf.2
  refine ⟨N, fun n hn => ?_⟩
  rw [isAddLeftInvariant_eq_smul μ Measure.addHaar]
  apply Integrable.smul_measure_nnreal
  apply hN.mono' (hf.measurable.norm.div ((measurable_const.add measurable_id.norm).pow_const _)).aestronglyMeasurable
  filter_upwards with x
  change ‖‖f x‖ / (1 + ‖x‖) ^ n‖ ≤ ‖f x‖ / (1 + ‖x‖) ^ N
  rw [Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    (pow_le_pow_right₀ (by simp) hn)

/-- Pairing an estimated coefficient with a rapidly decreasing scalar test. -/
theorem integrable_mul (hf : AnalyticEstimate f) (μ : Measure E) [μ.IsAddHaarMeasure]
    (hg : AEStronglyMeasurable g μ)
    (hdec : ∀ n : ℕ, ∃ C : ℝ, ∀ x, ‖g x‖ * (1 + ‖x‖) ^ n ≤ C) :
    Integrable (fun x => f x * g x) μ := by
  obtain ⟨N, hN⟩ := hf.weighted μ
  obtain ⟨C, hC⟩ := hdec N
  refine ((hN N le_rfl).mul_const C).mono' (hf.measurable.aestronglyMeasurable.mul hg) ?_
  filter_upwards with x
  rw [norm_mul, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

/-- The estimate in particular follows from a pointwise polynomial bound. -/
theorem of_polynomial (ha : AnalyticOnNhd ℝ f Set.univ) {C : ℝ} {d : ℕ}
    (hb : ∀ x, ‖f x‖ ≤ C * (1 + ‖x‖) ^ d) : AnalyticEstimate f := by
  let n := Module.finrank ℝ E + 1
  have hn : (Module.finrank ℝ E : ℝ) < n := by simp [n]
  have hi := (integrable_one_add_norm (μ := (Measure.addHaar : Measure E)) hn).const_mul C
  refine ⟨ha, d + n, hi.mono' ?_ ?_⟩
  · exact (ha.continuous.measurable.norm.div
      ((measurable_const.add measurable_id.norm).pow_const _)).aestronglyMeasurable
  filter_upwards with x
  change ‖‖f x‖ / (1 + ‖x‖) ^ (d + n)‖ ≤ C * (1 + ‖x‖) ^ (-(n : ℝ))
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast,
    ← div_eq_mul_inv, pow_add, ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr (hb x)) (by positivity)

theorem zero : AnalyticEstimate (fun _ : E => 0) := by
  exact ⟨analyticOnNhd_const, 0, by simp⟩

theorem const_mul (hf : AnalyticEstimate f) (c : ℂ) : AnalyticEstimate (fun x => c * f x) := by
  obtain ⟨N, hN⟩ := hf.2
  refine ⟨analyticOnNhd_const.mul hf.1, N, ?_⟩
  simpa only [norm_mul, mul_div_assoc] using hN.const_mul ‖c‖

theorem add (hf : AnalyticEstimate f) (hg : AnalyticEstimate g) :
    AnalyticEstimate (fun x => f x + g x) := by
  obtain ⟨m, hm⟩ := hf.weighted Measure.addHaar
  obtain ⟨n, hn⟩ := hg.weighted Measure.addHaar
  refine ⟨hf.1.add hg.1, max m n, ((hm _ (le_max_left m n)).add
    (hn _ (le_max_right m n))).mono' ?_ ?_⟩
  · exact ((hf.measurable.add hg.measurable).norm.div
      ((measurable_const.add measurable_id.norm).pow_const _)).aestronglyMeasurable
  filter_upwards with x
  simp only [Pi.add_apply, Real.norm_of_nonneg (show 0 ≤ ‖f x + g x‖ / (1 + ‖x‖) ^ max m n by positivity),
    ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)

theorem sub (hf : AnalyticEstimate f) (hg : AnalyticEstimate g) :
    AnalyticEstimate (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.const_mul (-1))

theorem sum {ι : Type*} (s : Finset ι) {p : ι → E → ℂ}
    (hp : ∀ i ∈ s, AnalyticEstimate (p i)) : AnalyticEstimate (fun x => ∑ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (zero (E := E))
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hp a (Finset.mem_insert_self ..)).add (ih fun i hi => hp i (Finset.mem_insert_of_mem hi))

end AnalyticEstimate

end Weight

section Splitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U W V : Submodule ℝ E}

/-- Pullback of the dual parameters under addition, in Riesz coordinates. -/
def projectPair (U W V : Submodule ℝ E) : V →L[ℝ] U × W :=
  (U.orthogonalProjectionOnto.comp V.subtypeL).prod (W.orthogonalProjectionOnto.comp V.subtypeL)

theorem projectPair_bijective (hd : Disjoint U W) (hs : U ⊔ W = V) :
    Function.Bijective (projectPair U W V) := by
  have hi : Function.Injective (projectPair U W V).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hu : U.orthogonalProjectionOnto (x : E) = 0 := congrArg Prod.fst hx
    have hw : W.orthogonalProjectionOnto (x : E) = 0 := congrArg Prod.snd hx
    have hx' : (x : E) ∈ Vᗮ := by
      rw [show Vᗮ = Uᗮ ⊓ Wᗮ by rw [Submodule.inf_orthogonal, hs]]
      exact ⟨Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hu,
        Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hw⟩
    exact Subtype.ext (Submodule.disjoint_def.mp V.orthogonal_disjoint _ x.property hx')
  have he : Module.finrank ℝ V = Module.finrank ℝ (U × W) := by
    have hr := U.finrank_sup_add_finrank_inf_eq W
    rw [hs, hd.eq_bot, finrank_bot, add_zero] at hr
    rw [Module.finrank_prod, hr]
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- The two-variable estimate for a pair with nonzero splitting determinant. -/
theorem AnalyticEstimate.project_mul {f : U → ℂ} {g : W → ℂ}
    (hf : AnalyticEstimate f) (hg : AnalyticEstimate g)
    (hu : U ≤ V) (hw : W ≤ V) (hd : measureFactor U W V ≠ 0) :
    AnalyticEstimate (fun x : V => f (U.orthogonalProjectionOnto (x : E)) *
      g (W.orthogonalProjectionOnto (x : E))) := by
  obtain ⟨hd', hs⟩ := (measureFactor_ne_zero_iff hu hw).mp hd
  let e : V ≃L[ℝ] U × W :=
    (LinearEquiv.ofBijective (projectPair U W V).toLinearMap
      (projectPair_bijective hd' hs)).toContinuousLinearEquiv
  have ha : AnalyticOnNhd ℝ (fun x : V => f (e x).1 * g (e x).2) Set.univ :=
    (hf.1.comp ((U.orthogonalProjectionOnto.comp V.subtypeL).analyticOnNhd _) (Set.mapsTo_univ _ _)).mul
      (hg.1.comp ((W.orthogonalProjectionOnto.comp V.subtypeL).analyticOnNhd _) (Set.mapsTo_univ _ _))
  obtain ⟨m, hm⟩ := hf.2
  obtain ⟨n, hn⟩ := hg.2
  have hprod := hm.mul_prod hn
  let μ : Measure V := Measure.addHaar
  have : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  have hmap : Integrable (fun z : U × W =>
      ‖f z.1‖ / (1 + ‖z.1‖) ^ m * (‖g z.2‖ / (1 + ‖z.2‖) ^ n)) (μ.map e) := by
    rw [isAddLeftInvariant_eq_smul (μ.map e)
      ((Measure.addHaar : Measure U).prod (Measure.addHaar : Measure W))]
    exact hprod.smul_measure_nnreal
  refine ⟨ha, m + n, (hmap.comp_measurable e.continuous.measurable).mono' ?_ ?_⟩
  · exact (ha.continuous.measurable.norm.div
      ((measurable_const.add measurable_id.norm).pow_const _)).aestronglyMeasurable
  filter_upwards with x
  change ‖‖f (e x).1 * g (e x).2‖ / (1 + ‖x‖) ^ (m + n)‖ ≤
    ‖f (e x).1‖ / (1 + ‖(e x).1‖) ^ m * (‖g (e x).2‖ / (1 + ‖(e x).2‖) ^ n)
  rw [Real.norm_of_nonneg (by positivity), norm_mul, div_mul_div_comm, pow_add]
  have h₁ : ‖(e x).1‖ ≤ ‖x‖ := U.norm_orthogonalProjectionOnto_apply_le (x : E)
  have h₂ : ‖(e x).2‖ ≤ ‖x‖ := W.norm_orthogonalProjectionOnto_apply_le (x : E)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul (pow_le_pow_left₀ (by positivity) (by gcongr) _)
      (pow_le_pow_left₀ (by positivity) (by gcongr) _) (by positivity) (by positivity))

/-- A zero determinant needs no bound on either factor. -/
theorem estimate_summand {f : U → ℂ} {g : W → ℂ}
    (hu : U ≤ V) (hw : W ≤ V)
    (h : measureFactor U W V ≠ 0 → AnalyticEstimate f ∧ AnalyticEstimate g) :
    AnalyticEstimate (fun x : V => (measureFactor U W V : ℂ) *
      f (U.orthogonalProjectionOnto (x : E)) * g (W.orthogonalProjectionOnto (x : E))) := by
  by_cases hd : measureFactor U W V = 0
  · simpa [hd] using (AnalyticEstimate.zero (E := V))
  · simp only [mul_assoc]
    exact ((h hd).1.project_mul (h hd).2 hu hw hd).const_mul _

end Splitting

end Langlands.TraceFormula.Ordinary.OutsideEstimate
