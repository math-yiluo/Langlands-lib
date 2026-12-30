import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoTraceSlice
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoAsymptotic

/-! # Split Weyl measure and its pushforward to SL₂ -/

noncomputable section

open Matrix MeasureTheory Set
open scoped ENNReal NNReal

universe u

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F] [LocallyCompactSpace F] [IsUltrametricDist F]
  [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure]
  (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F))
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)
local notation "P" => diagonal F × F × F

/-- The product of torus and quotient measures weighted by the absolute
discriminant, before division by the Weyl order. -/
def splitWeylMeasure : Measure (diagonal F × Q) :=
  (dt.prod dq).withDensity (fun p => haarScale (discriminant F p.1))

omit [IsUltrametricDist F] in
theorem measurable_splitConjugacy : Measurable (splitConjugacy (F := F)) := by
  have := secondCountable_group (F := F)
  have : OpensMeasurableSpace Q :=
    opensMeasurableSpace_iff_forall_measurableSet.mpr fun _ hs =>
      (hs.preimage QuotientGroup.continuous_mk).measurableSet
  exact continuous_splitConjugacy.measurable

theorem measurable_discriminantScale :
    Measurable (fun p : diagonal F × Q => haarScale (discriminant F p.1)) := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have hd : Continuous (fun t : diagonal F => discriminant F t) := by
    simp only [discriminant, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    fun_prop
  exact measurable_haarScale.comp (hd.measurable.comp measurable_fst)

private theorem lintegral_split_cell [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [μ.IsAddHaarMeasure] {c : ℝ≥0} (hc : gaussMeasure dg = c • dt.prod (μ.prod μ))
    {f : G → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in (ellipticSet F)ᶜ, f x ∂dg) =
      c * ∫⁻ z in splitTraces F, ∫⁻ t, ∫⁻ a, f (traceCell (t,a,z)) ∂μ ∂dt ∂μ := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have := secondCountable_group (F := F)
  have := sigmaFinite_diagonal dt
  have he : traceCell ⁻¹' (ellipticSet F)ᶜ = {p : P | p.2.2 ∈ splitTraces F} := by
    ext ⟨t,a,z⟩
    change traceCell (t,a,z) ∉ ellipticSet F ↔ z ∈ splitTraces F
    rw [notMem_ellipticSet_iff_trace, (traceCell_spec t a z).2.2]
  have hm : Measurable (fun p : P => f (traceCell p)) := hf.comp continuous_traceCell.measurable
  have hsub : MeasurableSet {p : P | p.2.2 ∈ splitTraces F} :=
    (measurable_snd.comp measurable_snd) measurableSet_splitTraces
  let g (p : P) := {p : P | p.2.2 ∈ splitTraces F}.indicator (fun p => f (traceCell p)) p
  have hg : Measurable g := hm.indicator hsub
  conv_lhs => rw [← map_traceCell μ dg dt hc]
  rw [Measure.restrict_map continuous_traceCell.measurable measurableSet_ellipticSet.compl,
    lintegral_map hf continuous_traceCell.measurable, he, Measure.restrict_smul,
    lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, ← lintegral_indicator hsub]
  congr 1
  rw [lintegral_prod g hg.aemeasurable]
  have hm' : Measurable (fun p : F × diagonal F => ∫⁻ a, f (traceCell (p.2,a,p.1)) ∂μ) := by
    apply Measurable.lintegral_prod_right
    exact hm.comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
  rw [lintegral_lintegral_swap (f := fun z t => ∫⁻ a, f (traceCell (t,a,z)) ∂μ) hm'.aemeasurable]
  apply lintegral_congr
  intro t
  have hgt : Measurable (fun p : F × F => g (t,p)) := hg.comp measurable_prodMk_left
  rw [lintegral_prod_symm _ hgt.aemeasurable, ← lintegral_indicator measurableSet_splitTraces]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ splitTraces F <;> simp [g, hz]

/-- The split conjugacy map counts almost every nonelliptic element twice. -/
theorem map_splitWeylMeasure [SigmaFinite dq]
    (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1) (hw : IsWeilQuotient F dg dt dq) :
    (splitWeylMeasure dt dq).map splitConjugacy = (2 : ℝ≥0∞) • dg.restrict (ellipticSet F)ᶜ := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  let μ : Measure F := Measure.addHaar
  have : μ.IsAddHaarMeasure := by unfold μ; infer_instance
  obtain ⟨c,hc⟩ := gaussMeasure_eq dg dt μ
  have hq := gaussQuotient_measure dg dt dq μ ht hw hc
  apply Measure.ext_of_lintegral
  intro f hf
  have hm : Measurable (fun p : diagonal F × Q => f (splitConjugacy p)) :=
    hf.comp measurable_splitConjugacy
  have hd := measurable_discriminantScale (F := F)
  rw [lintegral_map hf measurable_splitConjugacy, splitWeylMeasure,
    lintegral_withDensity_eq_lintegral_mul _ hd hm, lintegral_prod _ (hd.mul hm).aemeasurable,
    lintegral_smul_measure, smul_eq_mul, lintegral_split_cell dg dt μ hc hf,
    mul_left_comm (2 : ℝ≥0∞), ← lintegral_gauss_split μ dt hf,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply lintegral_congr
  intro γ
  have hm' : Measurable (fun q : Q => f (splitConjugacy (γ,q))) := hm.comp measurable_prodMk_left
  simp only [Pi.mul_apply]
  rw [lintegral_const_mul _ hm', hq, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    lintegral_map hm' measurable_gaussQuotient, mul_left_comm]

/-- Weyl integration for complex integrable functions with the elliptic term
left as a group integral. -/
theorem weylIntegral [SigmaFinite dq]
    (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1) (hw : IsWeilQuotient F dg dt dq) :
    IsWeylIntegral dg dt dq := by
  intro ψ hψ
  have := sigmaFinite_diagonal dt
  have hpush := map_splitWeylMeasure dg dt dq ht hw
  have hi : Integrable ψ ((splitWeylMeasure dt dq).map splitConjugacy) := by
    rw [hpush]
    exact hψ.restrict.smul_measure (by norm_num)
  have hp := hi.comp_measurable measurable_splitConjugacy
  have hlim : ∀ᵐ p : diagonal F × Q ∂dt.prod dq, haarScale (discriminant F p.1) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hd := measurable_discriminantScale (F := F)
  have hi' := (integrable_withDensity_iff_integrable_smul' hd hlim).mp hp
  simp only [Function.comp_apply] at hi'
  have he := integral_map measurable_splitConjugacy.aemeasurable hi.aestronglyMeasurable
  rw [hpush, integral_smul_measure, splitWeylMeasure,
    integral_withDensity_eq_integral_toReal_smul hd hlim, integral_prod _ hi'] at he
  simp only [haarScale, ENNReal.toReal_ofReal (normalizedAbs_nonneg _),
    Complex.real_smul, integral_const_mul, splitConjugacy] at he
  rw [← integral_add_compl measurableSet_ellipticSet hψ]
  congr 1
  rw [← he]
  norm_num
  ring

/-- Ordinary Weyl integration for all the normalized measures in the
nonarchimedean local formula. -/
theorem ordinaryWeylFamily : IsOrdinaryWeylFamily.{u} := by
  intro K _ _ _ _ _ _ μ _ ν _ ρ ht hw hσ
  exact weylIntegral μ ν ρ ht hw

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
