import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoKernelLimit
import Mathlib.MeasureTheory.Function.L2Space

/-! # Separation of the normalized orbital integrals for the split Levi of SL₂ -/

noncomputable section

open Matrix MeasureTheory ComplexConjugate Filter

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
  [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)
local notation "D" => diagonal F × Q × Q

variable (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F))

/-- One normalized orbital integral, with a real weight on the conjugating quotient. -/
def singleOrbital (w : Q → ℝ) (f : G → ℂ) (t : diagonal F) : ℂ :=
  (Real.sqrt (normalizedAbs F (discriminant F t)) : ℂ) *
    ∫ q, f (splitConjugacy (t,q)) * (w q : ℂ) ∂dq

variable {dq}

theorem measurable_singleOrbital [SFinite dq] {w : Q → ℝ} (hw : Continuous w)
    {f : G → ℂ} (hf : Continuous f) : Measurable (singleOrbital dq w f) := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have := secondCountable_group (F := F)
  have : OpensMeasurableSpace Q :=
    opensMeasurableSpace_iff_forall_measurableSet.mpr fun _ hs =>
      (hs.preimage QuotientGroup.continuous_mk).measurableSet
  have hd : Continuous (fun t : diagonal F => discriminant F t) := by
    simp only [discriminant, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    fun_prop
  have hi : Continuous (fun p : diagonal F × Q => f (splitConjugacy p) * (w p.2 : ℂ)) :=
    (hf.comp continuous_splitConjugacy).mul (Complex.continuous_ofReal.comp (hw.comp continuous_snd))
  exact (Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp
    (measurable_normalizedAbs.comp hd.measurable))).mul
    hi.stronglyMeasurable.integral_prod_right'.measurable

omit [IsUltrametricDist F] [BorelSpace (SpecialLinearGroup (Fin 2) F)] in
theorem singleOrbital_mul_conj [SFinite dq] (u w : Q → ℝ) (f g : G → ℂ) (t : diagonal F) :
    singleOrbital dq u f t * conj (singleOrbital dq w g t) =
      ∫ p, splitDensity f g (t,p) * ((u p.1 * w p.2 : ℝ) : ℂ) ∂dq.prod dq := by
  let a := fun q => f (splitConjugacy (t,q)) * (u q : ℂ)
  let b := fun q => g (splitConjugacy (t,q)) * (w q : ℂ)
  have he : (fun p : Q × Q => splitDensity f g (t,p) * ((u p.1 * w p.2 : ℝ) : ℂ)) =
      fun p => (normalizedAbs F (discriminant F t) : ℂ) * (a p.1 * conj (b p.2)) := by
    funext p
    simp only [splitDensity, orbitalDensity, a, b, splitConjugacy, Complex.ofReal_mul,
      map_mul, Complex.conj_ofReal]
    ring
  rw [he, integral_const_mul, integral_prod_mul a (fun q => conj (b q)), integral_conj]
  unfold singleOrbital
  rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (normalizedAbs_nonneg _)]

namespace Uniformizer

variable (π : Uniformizer F) {ζ : Subgroup.center (SpecialLinearGroup (Fin 2) F) →* Circle}
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure] (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
  (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F)) (hw : IsWeilQuotient F dg dt dq)
local notation "S" => π.GroupSchwartz ζ
local notation "μ" => dt.prod (dq.prod dq)
local notation "da" => (ENNReal.ofReal (π.step)⁻¹ • (volume : Measure ℝ))
local notation "v" => orbitalWeight (volumeWeight F da)

/-- Width in units of the logarithmic step. -/
def scaledWidth (q : Q) : ℝ := π.step⁻¹ * quotientWidth q

omit [IsUltrametricDist F] [LocallyCompactSpace F] [MeasurableSpace G] [BorelSpace G] in
theorem continuous_scaledWidth : Continuous π.scaledWidth :=
  continuous_const.mul continuous_quotientWidth

omit [LocallyCompactSpace F] [MeasurableSpace G] [BorelSpace G] in
theorem scaledWidth_nonneg (q : Q) : 0 ≤ π.scaledWidth q :=
  mul_nonneg (inv_nonneg.mpr π.step_pos.le) (quotientWidth_nonneg q)

omit [LocallyCompactSpace F] [MeasurableSpace G] [BorelSpace G] in
theorem orbitalVolume_eq_add (p : Q × Q) :
    (v) p = π.scaledWidth p.1 + π.scaledWidth p.2 := by
  rw [orbitalWeight, volumeWeight_smul_volume (inv_nonneg.mpr π.step_pos.le), mul_add]
  rfl

include ht hw in
theorem singleOrbital_pairing (f g : S) {u w : Q → ℝ} (hu : Continuous u) (hw' : Continuous w)
    (hb : ∀ p : Q × Q, |u p.1 * w p.2| ≤ 1 + (v) p) :
    Integrable (fun z => splitDensity f g z * ((u z.2.1 * w z.2.2 : ℝ) : ℂ)) μ ∧
    Integrable (fun t => singleOrbital dq u f t * conj (singleOrbital dq w g t)) dt ∧
    (∫ t, singleOrbital dq u f t * conj (singleOrbital dq w g t) ∂dt) =
      ∫ z, splitDensity f g z * ((u z.2.1 * w z.2.2 : ℝ) : ℂ) ∂μ := by
  have := sigmaFinite_diagonal dt
  have := sigmaFinite_of_weil dg dt dq ht hw
  have := secondCountable_group (F := F)
  have : OpensMeasurableSpace Q :=
    opensMeasurableSpace_iff_forall_measurableSet.mpr fun _ hs =>
      (hs.preimage QuotientGroup.continuous_mk).measurableSet
  have hm : Measurable (fun z : D => ((u z.2.1 * w z.2.2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      ((hu.measurable.comp (measurable_fst.comp measurable_snd)).mul
        (hw'.measurable.comp (measurable_snd.comp measurable_snd)))
  have hi := (π.continuousDensity_split_multiplier dg dt ht dq hw π.step_pos _ hm
    (fun z => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hb z.2)).integrable (f,g)
  simp_rw [singleOrbital_mul_conj]
  exact ⟨hi, hi.integral_prod_left, (integral_prod _ hi).symm⟩

include ht hw in
/-- The ordinary normalized transform belongs to `L²` of the split torus. -/
theorem memLp_singleOrbital (f : S) : MemLp (singleOrbital dq 1 f) 2 dt := by
  have := sigmaFinite_of_weil dg dt dq ht hw
  have hi := (π.singleOrbital_pairing dg dt ht dq hw f f (u := 1) (w := 1)
    continuous_const continuous_const (fun p => by
      simp only [Pi.one_apply, one_mul, abs_one]
      exact le_add_of_nonneg_right ENNReal.toReal_nonneg)).2.1
  apply (memLp_two_iff_integrable_sq_norm
    (measurable_singleOrbital (w := 1) continuous_const
      (π.continuous_groupSchwartz f)).aestronglyMeasurable).2
  simpa only [norm_mul, RCLike.norm_conj, ← pow_two] using hi.norm

include ht hw in
/-- Separate the volume term into its two absolutely convergent mixed pairings. -/
theorem volumeOrbital_pairings (f g : S) :
    Integrable (fun t => singleOrbital dq π.scaledWidth f t * conj (singleOrbital dq 1 g t)) dt ∧
    Integrable (fun t => singleOrbital dq 1 f t * conj (singleOrbital dq π.scaledWidth g t)) dt ∧
    (∫ t, volumeOrbital F da dq f g t ∂dt) =
      (∫ t, singleOrbital dq π.scaledWidth f t * conj (singleOrbital dq 1 g t) ∂dt) +
      (∫ t, singleOrbital dq 1 f t * conj (singleOrbital dq π.scaledWidth g t) ∂dt) := by
  obtain ⟨hl, hl', el⟩ := π.singleOrbital_pairing dg dt ht dq hw f g (w := 1)
    π.continuous_scaledWidth continuous_const (fun p => by
      rw [Pi.one_apply, mul_one, abs_of_nonneg (π.scaledWidth_nonneg _), orbitalVolume_eq_add]
      linarith [π.scaledWidth_nonneg p.2])
  obtain ⟨hr, hr', er⟩ := π.singleOrbital_pairing dg dt ht dq hw f g (u := 1)
    continuous_const π.continuous_scaledWidth (fun p => by
      rw [Pi.one_apply, one_mul, abs_of_nonneg (π.scaledWidth_nonneg _), orbitalVolume_eq_add]
      linarith [π.scaledWidth_nonneg p.1])
  refine ⟨hl', hr', ?_⟩
  rw [(π.volumeOrbital_integral dg dt ht dq hw (f,g)).2, el, er, ← integral_add hl hr]
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    simp only [orbitalVolume_eq_add, Pi.one_apply, one_mul, mul_one, Complex.ofReal_add, mul_add]

include ht hw in
theorem kernelDistribution_pairings (f g : π.SphericalSchwartz ζ) :
    π.kernelDistribution dg (π.sphericalTensor f g) =
      ellipticTerm F dg f g - (1 / 2 : ℂ) *
        ((∫ t, singleOrbital dq π.scaledWidth f t * conj (singleOrbital dq 1 g t) ∂dt) +
        (∫ t, singleOrbital dq 1 f t * conj (singleOrbital dq π.scaledWidth g t) ∂dt)) := by
  rw [π.kernelDistribution_tensor dg dt ht dq hw, volumeGeometricSide]
  have he := (π.volumeOrbital_pairings dg dt ht dq hw (π.sphericalEquiv f) (π.sphericalEquiv g)).2.2
  simp only [show (π.sphericalEquiv f : G → ℂ) = f from funext (π.sphericalEquiv_apply f),
    show (π.sphericalEquiv g : G → ℂ) = g from funext (π.sphericalEquiv_apply g)] at he
  rw [he]

include ht hw in
/-- If both tests have zero ordinary split orbital integrals almost everywhere,
only the elliptic term remains. -/
theorem kernelDistribution_eq_elliptic (f g : π.SphericalSchwartz ζ)
    (hf : singleOrbital dq 1 f =ᵐ[dt] 0) (hg : singleOrbital dq 1 g =ᵐ[dt] 0) :
    π.kernelDistribution dg (π.sphericalTensor f g) = ellipticTerm F dg f g := by
  rw [π.kernelDistribution_pairings dg dt ht dq hw]
  have hl : (fun t => singleOrbital dq π.scaledWidth f t * conj (singleOrbital dq 1 g t))
      =ᵐ[dt] fun _ => 0 := by
    filter_upwards [hg] with t ht'
    simp only [ht', Pi.zero_apply, map_zero, mul_zero]
  have hr : (fun t => singleOrbital dq 1 f t * conj (singleOrbital dq π.scaledWidth g t))
      =ᵐ[dt] fun _ => 0 := by
    filter_upwards [hf] with t ht'
    simp only [ht', Pi.zero_apply, zero_mul]
  rw [integral_congr_ae hl, integral_congr_ae hr]
  simp

end Uniformizer
end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
