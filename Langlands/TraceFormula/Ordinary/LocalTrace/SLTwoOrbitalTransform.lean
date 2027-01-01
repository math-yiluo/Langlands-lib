import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoGapSquare

/-! # The weighted orbital transform into `L¹` and `L²` of the split torus of SL₂ -/

noncomputable section

open Matrix MeasureTheory Filter Langlands.HarishChandraSchwartz
open scoped ENNReal Topology

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] (π : Uniformizer F)

section Torus

variable [MeasurableSpace (diagonal F)] [BorelSpace (diagonal F)]
  (dt : Measure (diagonal F)) [dt.IsMulLeftInvariant]
  (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)

include ht in
theorem integrable_length_decay : Integrable (fun t => 1 / (π.length t + 1)^2) dt := by
  let s := fun n : ℤ => {t : diagonal F | height F t = -(n : ℝ) * π.step}
  let a := fun n : ℤ => 1 / (|(n : ℝ)| + 1)^2
  let f := fun t => 1 / (π.length t + 1)^2
  have hs (n : ℤ) : MeasurableSet (s n) :=
    (isClosed_eq continuous_height continuous_const).measurableSet
  have hm (n : ℤ) : dt (s n) = 1 := by
    apply measure_height_eq dt ht
    rw [← π.height_point n 1]
    exact height_mem _
  have he (n : ℤ) (t : diagonal F) (ht' : t ∈ s n) : f t = a n := by
    change height F t = -(n : ℝ) * π.step at ht'
    unfold f a
    rw [π.length_eq, ht', abs_mul, abs_neg,
      abs_of_pos π.step_pos, mul_div_cancel_right₀ _ π.step_pos.ne']
  have hi (n : ℤ) : IntegrableOn f (s n) dt := by
    exact (integrableOn_const (C := a n) (by rw [hm]; exact ENNReal.one_ne_top)).congr_fun
      (fun t ht' => (he n t ht').symm) (hs n)
  have ha : Summable a := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [a, abs_of_nonneg] using h
  have hu : (⋃ n, s n) = Set.univ := by
    refine Set.eq_univ_of_forall fun t => ?_
    obtain ⟨n,u,rfl⟩ := π.point_surjective t
    exact Set.mem_iUnion.mpr ⟨n, π.height_point n u⟩
  change Integrable f dt
  rw [← integrableOn_univ, ← hu]
  apply integrableOn_iUnion_of_summable_integral_norm hi
  apply Summable.of_norm_bounded ha
  intro n
  refine (norm_setIntegral_le_of_norm_le_const (C := a n) (by rw [hm]; exact ENNReal.one_lt_top)
    (fun t ht' => ?_)).trans ?_
  · rw [norm_norm, he n t ht', Real.norm_eq_abs, abs_of_nonneg (by unfold a; positivity)]
  · simp [Measure.real, hm]

/-- A common envelope for ordinary orbital integrals and those weighted by the width. -/
def orbitalEnvelope (t : diagonal F) : ℝ := 1 / (π.length t + 1)^2 + π.orbitalExcess t

include ht in
theorem memLp_orbitalEnvelope [LocallyCompactSpace F] [IsLocallyFiniteMeasure dt]
    {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) : MemLp π.orbitalEnvelope p dt := by
  have hi := π.integrable_length_decay dt ht
  obtain ⟨he,he'⟩ := π.integrable_orbitalLoss_sub_one dt ht
  rcases hp with rfl | rfl
  · exact memLp_one_iff_integrable.mpr (hi.add he)
  refine MemLp.add ?_ he'
  apply (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
  refine hi.mono' (hi.aestronglyMeasurable.pow 2) (ae_of_all _ fun t => ?_)
  have hl := π.length_nonneg t
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [sq (1 / _)]
  apply mul_le_of_le_one_right (by positivity)
  exact div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)

end Torus

variable [LocallyCompactSpace F]
  [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure] (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
  (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F)) (hw : IsWeilQuotient F dg dt dq)
  {ζ : Subgroup.center (SpecialLinearGroup (Fin 2) F) →* Circle}
  {w : (SpecialLinearGroup (Fin 2) F ⧸ diagonal F) → ℝ}
  (hc : Continuous w) (hb : ∀ q, |w q| ≤ 1 + π.scaledWidth q)

include ht hw hb in
theorem norm_singleOrbital_le_envelope (f : π.GroupSchwartz ζ) (t : diagonal F) :
    ‖singleOrbital dq w f t‖ ≤ π.groupSeminorm 5 f * orbitalBound dg * π.orbitalEnvelope t := by
  have he : 0 ≤ π.orbitalExcess t := sub_nonneg.mpr (π.one_le_orbitalLoss t)
  have hl : 1 ≤ (π.length t + 1)^2 := one_le_pow₀ (le_add_of_nonneg_left (π.length_nonneg t))
  refine (π.norm_singleOrbital_le dg dt ht dq hw f hb t 2).trans ?_
  rw [mul_div_assoc, mul_right_comm, orbitalEnvelope]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (apply_nonneg _ _) ENNReal.toReal_nonneg)
  conv_lhs => rw [show π.orbitalLoss t = 1 + π.orbitalExcess t by unfold orbitalExcess; ring, add_div]
  exact add_le_add le_rfl (div_le_self he hl)

include ht hw hc hb in
theorem memLp_weighted_singleOrbital {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2) (f : π.GroupSchwartz ζ) :
    MemLp (singleOrbital dq w f) p dt := by
  have := sigmaFinite_of_weil dg dt dq ht hw
  have hm := measurable_singleOrbital (dq := dq) hc (π.continuous_groupSchwartz f)
  exact ((π.memLp_orbitalEnvelope dt ht hp).const_mul _).mono' hm.aestronglyMeasurable
    (ae_of_all _ (π.norm_singleOrbital_le_envelope dg dt ht dq hw hb f))

include ht hw hc hb in
theorem integrable_singleOrbital (f : π.GroupSchwartz ζ) : Integrable (singleOrbital dq w f) dt :=
  memLp_one_iff_integrable.mp (π.memLp_weighted_singleOrbital dg dt ht dq hw hc hb (.inl rfl) f)

include ht hw hc hb in
theorem singleOrbital_add (f g : π.GroupSchwartz ζ) (t : diagonal F) :
    singleOrbital dq w (f + g : π.GroupSchwartz ζ) t =
      singleOrbital dq w f t + singleOrbital dq w g t := by
  simp only [singleOrbital, CentralSchwartz.coe_add, Pi.add_apply, add_mul]
  by_cases hg : eigenGap t = 0
  · rw [sqrt_discriminant, hg]
    simp [normalizedAbs]
  rw [integral_add (π.integrable_orbit_integrand dg dt ht dq hw f hc hb hg)
    (π.integrable_orbit_integrand dg dt ht dq hw g hc hb hg), mul_add]

variable {p : ℝ≥0∞} (hp : p = 1 ∨ p = 2)

private def orbitalLinear : π.GroupSchwartz ζ →ₗ[ℂ] Lp ℂ p dt where
  toFun f := (π.memLp_weighted_singleOrbital dg dt ht dq hw hc hb hp f).toLp _
  map_add' f g := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
    filter_upwards [MemLp.coeFn_toLp (π.memLp_weighted_singleOrbital dg dt ht dq hw hc hb hp f),
      MemLp.coeFn_toLp (π.memLp_weighted_singleOrbital dg dt ht dq hw hc hb hp g)] with t hf hg
    rw [Pi.add_apply, hf, hg, π.singleOrbital_add dg dt ht dq hw hc hb]
  map_smul' c f := by
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
    filter_upwards [MemLp.coeFn_toLp (π.memLp_weighted_singleOrbital dg dt ht dq hw hc hb hp f)]
      with t hf
    rw [Pi.smul_apply, hf]
    simp only [singleOrbital, CentralSchwartz.coe_smul, Pi.smul_apply, smul_eq_mul,
      mul_assoc, integral_const_mul, RingHom.id_apply]
    ring

/-- The normalized orbital integral as a continuous linear map to `L¹` or `L²`.
The real weight can be any continuous function bounded in absolute value by
one plus the scaled width of the conjugating coset. -/
def orbitalTransform [Fact (1 ≤ p)] : π.GroupSchwartz ζ →L[ℂ] Lp ℂ p dt where
  toLinearMap := π.orbitalLinear dg dt ht dq hw hc hb hp
  cont := by
    let g := (π.memLp_orbitalEnvelope dt ht hp).toLp _
    let T := π.orbitalLinear (ζ := ζ) dg dt ht dq hw hc hb hp
    have hT (f : π.GroupSchwartz ζ) :
        ‖T f‖ ≤ π.groupSeminorm 5 f * orbitalBound dg * ‖g‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      have hf : ⇑(T f) =ᵐ[dt] singleOrbital dq w f :=
        (π.memLp_weighted_singleOrbital dg dt ht dq hw hc hb hp f).coeFn_toLp
      have hg : ⇑g =ᵐ[dt] π.orbitalEnvelope := (π.memLp_orbitalEnvelope dt ht hp).coeFn_toLp
      filter_upwards [hf,hg] with t ht' hg'
      rw [ht', hg', Real.norm_eq_abs]
      exact (π.norm_singleOrbital_le_envelope dg dt ht dq hw hb f t).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _)
          (mul_nonneg (apply_nonneg _ _) ENNReal.toReal_nonneg))
    apply continuous_of_continuousAt_zero T
    rw [ContinuousAt, map_zero]
    apply squeeze_zero_norm hT
    have h := (((π.continuous_groupSeminorm (ζ := ζ) 5).mul
      (continuous_const (y := orbitalBound dg))).mul (continuous_const (y := ‖g‖))).tendsto 0
    simpa using! h

theorem orbitalTransform_ae [Fact (1 ≤ p)] (f : π.GroupSchwartz ζ) :
    ⇑(π.orbitalTransform dg dt ht dq hw hc hb hp f) =ᵐ[dt] singleOrbital dq w f :=
  (π.memLp_weighted_singleOrbital dg dt ht dq hw hc hb hp f).coeFn_toLp

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer
