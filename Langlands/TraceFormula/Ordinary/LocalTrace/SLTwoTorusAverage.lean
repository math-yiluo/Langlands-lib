import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoTorusQuotient

/-! # Integrating the torus comparison against orbital densities -/

noncomputable section

open Matrix MeasureTheory Filter
open scoped Topology ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

/-- All admissible regularity parameters cut out the same half-line. -/
theorem regionFilter_eq_one (Λ : AddSubgroup ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2) :
    regionFilter Λ root δ = regionFilter Λ root 1 := by
  unfold regionFilter
  congr 2
  ext T
  simp only [Set.mem_ofPred_eq, root, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
    forall_const, Real.norm_eq_abs, one_mul]
  rcases le_or_gt 0 (T : ℝ) with h | h
  · rw [abs_of_nonneg h]
    exact iff_of_true (mul_le_mul_of_nonneg_right hδ' h) (by linarith)
  · exact iff_of_false (not_le.mpr (by linarith [mul_nonneg hδ.le (abs_nonneg (T : ℝ))]))
      (not_le.mpr (by linarith [abs_nonneg (T : ℝ)]))

universe u w

variable {F : Type u} [NormedField F] [IsUltrametricDist F]
  [MeasurableSpace (diagonal F)] [BorelSpace (diagonal F)]
  (dt : Measure (diagonal F)) [dt.IsMulLeftInvariant]
  (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
  {ℓ : ℝ} (hℓ : 0 < ℓ) (hΛ : lattice F = AddSubgroup.zmultiples ℓ)

local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)

/-- Integrate the actual cutoff on a translated torus, in orbital coordinates. -/
def orbitalCutoff (T : lattice F) (q : Q × Q) : ℂ :=
  ∫ t : diagonal F, (truncationData F).truncation T (q.1.out * t.val * q.2.out⁻¹) ∂dt

variable {Ω : Type w} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  {μ : Measure Ω} {p : Ω → (SpecialLinearGroup (Fin 2) F ⧸ diagonal F) ×
    (SpecialLinearGroup (Fin 2) F ⧸ diagonal F)} (hp : Continuous p) {f : Ω → ℂ}

local notation "v" => orbitalWeight (volumeWeight F (ENNReal.ofReal ℓ⁻¹ • volume))
local notation "E" => fun T : lattice F => orbitalWeight (fun x y : G => torusError dt ℓ x y T)

include ht hℓ hΛ hp in
/-- Dominated convergence with the volume-weighted density as majorant. -/
theorem integral_torusError_tendsto (hf : Integrable f μ)
    (hv : Integrable (fun z => f z * (v (p z) : ℂ)) μ) :
    (∀ T, Integrable (fun z => f z * (E T (p z) : ℂ)) μ) ∧
    Tendsto (fun T => ∫ z, f z * (E T (p z) : ℂ) ∂μ)
      (regionFilter (lattice F) root 1) (𝓝 0) := by
  have hm (T : lattice F) : AEStronglyMeasurable (fun z => f z * (E T (p z) : ℂ)) μ :=
    hf.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp ((continuous_orbitalError hℓ dt T).comp hp)).aestronglyMeasurable
  have hb (T : lattice F) (z : Ω) : ‖f z * (E T (p z) : ℂ)‖ ≤ ‖f z * (v (p z) : ℂ)‖ := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hn : 0 ≤ E T (p z) := (torusError_bounds hℓ hΛ dt ht _ _ T).1
    rw [abs_of_nonneg hn]
    exact (torusError_le_volumeWeight hℓ hΛ dt ht _ _ T).trans (le_abs_self _)
  refine ⟨fun T => hv.mono (hm T) (ae_of_all _ (hb T)), ?_⟩
  have : (regionFilter (lattice F) root 1).IsCountablyGenerated := by
    unfold regionFilter
    infer_instance
  have hlim (z : Ω) : Tendsto (fun T => f z * (E T (p z) : ℂ))
      (regionFilter (lattice F) root 1) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_torusError_eq_zero hℓ hΛ dt ht (p z).1.out⁻¹ (p z).2.out⁻¹]
      with T hT
    simp only [orbitalWeight, hT, Complex.ofReal_zero, mul_zero]
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (F := fun T z => f z * (E T (p z) : ℂ)) (f := fun _ => 0)
    (fun z => ‖f z * (v (p z) : ℂ)‖) (Eventually.of_forall hm)
    (Eventually.of_forall fun T => ae_of_all _ (hb T)) hv.norm (ae_of_all _ hlim)

include ht hℓ hΛ hp in
/-- The integral of the translated cutoff has affine main term with constant coefficient
`∫ f - ∫ f v`, even when the pairs of orbital classes range over a noncompact space. -/
theorem orbitalCutoff_hasConstantTerm (hf : Integrable f μ)
    (hv : Integrable (fun z => f z * (v (p z) : ℂ)) μ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2) :
    (∀ T, Integrable (fun z => f z * orbitalCutoff dt T (p z)) μ) ∧
    HasConstantTerm (lattice F) (regionFilter (lattice F) root δ)
      (fun T => ∫ z, f z * orbitalCutoff dt T (p z) ∂μ)
      ((∫ z, f z ∂μ) - ∫ z, f z * (v (p z) : ℂ) ∂μ) := by
  obtain ⟨hi, htend⟩ := integral_torusError_tendsto dt ht hℓ hΛ hp hf hv
  have he (T : lattice F) : (fun z => f z * orbitalCutoff dt T (p z)) =
      fun z => f z * (2 / (ℓ : ℂ) * |(T : ℝ)|) + (f z - f z * (v (p z) : ℂ)) +
        f z * (E T (p z) : ℂ) := by
    funext z
    have h := integral_torusCutoff_decomposition dt ℓ (p z).1.out⁻¹ (p z).2.out⁻¹ T
    rw [inv_inv] at h
    simp only [orbitalCutoff, h, orbitalWeight, mul_add, mul_sub, mul_one]
  rw [regionFilter_eq_one _ hδ hδ']
  constructor
  · intro T
    rw [he]
    exact ((hf.mul_const _).add (hf.sub hv)).add (hi T)
  refine ⟨affineWeight _ ((2 / (ℓ : ℂ)) * ∫ z, f z ∂μ)
    ((∫ z, f z ∂μ) - ∫ z, f z * (v (p z) : ℂ) ∂μ), htend.congr' ?_, affineWeight_constantTerm ..⟩
  rw [EventuallyEq, regionFilter, eventually_inf_principal]
  refine Eventually.of_forall fun T hT => ?_
  have hn : ‖(T : ℝ)‖ ≤ 2 * (T : ℝ) := by simpa [root] using hT ()
  have hT' : 0 ≤ (T : ℝ) := by linarith [norm_nonneg (T : ℝ)]
  dsimp only
  have hmain : Integrable (fun z => f z * (2 / (ℓ : ℂ) * |(T : ℝ)|) +
      (f z - f z * (v (p z) : ℂ))) μ := (hf.mul_const _).add (hf.sub hv)
  rw [he, integral_add hmain (hi T),
    integral_add (hf.mul_const _) (hf.sub' hv), integral_sub hf hv, integral_mul_const,
    affineWeight_eval, abs_of_nonneg hT']
  ring

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
