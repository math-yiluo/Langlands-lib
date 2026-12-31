import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoProductSchwartz
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoSchwartzVolume

/-! # Two-copy geometric distributions on the Cartan Schwartz space -/

noncomputable section

open Matrix MeasureTheory ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
  (π : Uniformizer F) {ζ : Subgroup.center (SpecialLinearGroup (Fin 2) F) →* Circle}
  [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure] (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
  (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F)) (hw : IsWeilQuotient F dg dt dq)
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)
local notation "D" => diagonal F × Q × Q
local notation "P" => π.ProductSchwartz ζ
local notation "da" => (ENNReal.ofReal (π.step)⁻¹ • (volume : Measure ℝ))
local notation "v" => orbitalWeight (volumeWeight F da)

/-- Evaluate a test on the elliptic conjugacy relation. -/
def productElliptic (h : P) (z : G × G) := h (z.1, z.2⁻¹ * z.1 * z.2)

/-- Evaluate on two split conjugates of the same torus element, with discriminant. -/
def productSplit (h : P) (z : D) :=
  (normalizedAbs F (discriminant F z.1) : ℂ) *
    h (splitConjugacy (z.1,z.2.1), splitConjugacy (z.1,z.2.2))

include ht in
theorem continuousDensity_productElliptic :
    ContinuousDensity ((dg.restrict (ellipticSet F)).prod dg) (π.productElliptic (ζ := ζ)) := by
  have := secondCountable_group (F := F)
  have hi := π.integrable_elliptic_radial dg dt ht
  have hd := π.continuousDensity_product (ζ := ζ) (x := Prod.fst) (r := 5)
    (y := fun z : G × G => z.2⁻¹ * z.1 * z.2) (a := fun _ => 1)
    (μ := (dg.restrict (ellipticSet F)).prod dg) (by
      intro h
      have hc := π.continuous_productSchwartz h
      apply Continuous.measurable
      fun_prop) (by simpa only [norm_one, mul_one] using hi)
  unfold productElliptic
  simpa only [mul_one] using hd

include ht hw in
theorem continuousDensity_productSplit_mul (a : D → ℂ) (hm : Measurable a)
    (ha : ∀ z, ‖a z‖ ≤ 1 + v z.2) :
    ContinuousDensity (dt.prod (dq.prod dq)) (fun (h : P) z => π.productSplit h z * a z) := by
  have := secondCountable_group (F := F)
  let x := fun z : D => splitConjugacy (z.1,z.2.1)
  let y := fun z : D => splitConjugacy (z.1,z.2.2)
  let b := fun z : D => (normalizedAbs F (discriminant F z.1) : ℂ) * a z
  have hx : Measurable x := measurable_splitConjugacy.comp (measurable_fst.prodMk measurable_snd.fst)
  have hy : Measurable y := measurable_splitConjugacy.comp (measurable_fst.prodMk measurable_snd.snd)
  have hb : Measurable b := by
    let : MeasurableSpace F := borel F
    have : BorelSpace F := ⟨rfl⟩
    have hd : Continuous (fun t : diagonal F => discriminant F t) := by
      simp only [discriminant, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
      fun_prop
    exact (Complex.continuous_ofReal.measurable.comp
      (measurable_normalizedAbs.comp (hd.measurable.comp measurable_fst))).mul hm
  have hi := (integrable_withDensity_iff (measurable_splitWeight π.step_pos)
    (ae_of_all _ fun z => (splitWeight_ne_top π.step z).lt_top)).mp
    (π.integrable_split_radial dg dt ht dq hw π.step_pos)
  have he : (fun (h : P) z => π.productSplit h z * a z) =
      (fun (h : P) z => h (x z, y z) * b z) := by
    funext h z
    unfold productSplit x y b
    ac_rfl
  rw [he]
  refine π.continuousDensity_product (r := 4) (fun h =>
    ((π.continuous_productSchwartz h).measurable.comp (hx.prodMk hy)).mul hb) ?_
  refine hi.mono' ((((π.measurable_radialDecay 4).comp hx).mul
    ((π.measurable_radialDecay 4).comp hy)).mul hb.norm).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have hd := normalizedAbs_nonneg (discriminant F z.1)
  have hv : 0 ≤ v z.2 := ENNReal.toReal_nonneg
  have hn := mul_nonneg (π.radialDecay_nonneg 4 (x z)) (π.radialDecay_nonneg 4 (y z))
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hn (norm_nonneg _)), splitWeight, haarScale,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hd, ENNReal.toReal_ofReal (add_nonneg zero_le_one hv)]
  apply mul_le_mul_of_nonneg_left _ hn
  unfold b
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd]
  exact mul_le_mul_of_nonneg_left (ha z) hd

include ht hw in
theorem continuousDensity_productSplit :
    ContinuousDensity (dt.prod (dq.prod dq)) (π.productSplit (ζ := ζ)) := by
  have hd := π.continuousDensity_productSplit_mul (ζ := ζ) dg dt ht dq hw (fun _ => 1)
    measurable_const (fun _ => by rw [norm_one]; exact le_add_of_nonneg_right ENNReal.toReal_nonneg)
  simpa only [mul_one] using hd

include ht hw in
theorem continuousDensity_productVolume :
    ContinuousDensity (dt.prod (dq.prod dq)) (fun (h : P) z => π.productSplit h z * (v z.2 : ℂ)) := by
  have := secondCountable_group (F := F)
  have : OpensMeasurableSpace Q :=
    opensMeasurableSpace_iff_forall_measurableSet.mpr fun _ hs =>
      (hs.preimage QuotientGroup.continuous_mk).measurableSet
  refine π.continuousDensity_productSplit_mul dg dt ht dq hw _
    (Complex.continuous_ofReal.measurable.comp
      ((continuous_orbitalVolume (F := F) π.step_pos).measurable.comp measurable_snd)) ?_
  intro z
  have hv : 0 ≤ v z.2 := ENNReal.toReal_nonneg
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]
  exact le_add_of_nonneg_left zero_le_one

/-- Elliptic contribution on general product tests. -/
def productEllipticIntegral : P →L[ℂ] ℂ :=
  π.productIntegral (μ := (dg.restrict (ellipticSet F)).prod dg)
    (x := Prod.fst) (y := fun z => z.2⁻¹ * z.1 * z.2) (a := fun _ => 1) (by
      simp only [mul_one]
      exact π.continuousDensity_productElliptic dg dt ht)

theorem productEllipticIntegral_apply (h : P) :
    π.productEllipticIntegral dg dt ht h =
      ∫ z, π.productElliptic h z ∂(dg.restrict (ellipticSet F)).prod dg := by
  change (∫ z, π.productElliptic h z * 1 ∂(dg.restrict (ellipticSet F)).prod dg) = _
  simp only [mul_one]

/-- The discriminant-weighted integral of the two split conjugates. -/
def productOrbitalIntegral : P →L[ℂ] ℂ :=
  π.productIntegral (μ := dt.prod (dq.prod dq))
    (x := fun z => splitConjugacy (z.1,z.2.1)) (y := fun z => splitConjugacy (z.1,z.2.2))
    (a := fun z => (normalizedAbs F (discriminant F z.1) : ℂ)) (by
      simp_rw [mul_comm _ (Complex.ofReal _)]
      exact π.continuousDensity_productSplit dg dt ht dq hw)

theorem productOrbitalIntegral_apply (h : P) :
    π.productOrbitalIntegral dg dt ht dq hw h = ∫ z, π.productSplit h z ∂dt.prod (dq.prod dq) := by
  apply integral_congr_ae
  exact ae_of_all _ fun z => mul_comm _ _

/-- The split integral with the volume of the height interval. -/
def productVolumeIntegral : P →L[ℂ] ℂ :=
  π.productIntegral (μ := dt.prod (dq.prod dq))
    (x := fun z => splitConjugacy (z.1,z.2.1)) (y := fun z => splitConjugacy (z.1,z.2.2))
    (a := fun z => (normalizedAbs F (discriminant F z.1) : ℂ) * (v z.2 : ℂ)) (by
      simp_rw [← mul_assoc, mul_comm _ (Complex.ofReal (normalizedAbs _ _))]
      exact π.continuousDensity_productVolume dg dt ht dq hw)

theorem productVolumeIntegral_apply (h : P) :
    π.productVolumeIntegral dg dt ht dq hw h =
      ∫ z, π.productSplit h z * (v z.2 : ℂ) ∂dt.prod (dq.prod dq) := by
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only [productSplit]
  ac_rfl

/-- Corrected geometric functional, with relative Weyl coefficient `1/2`. -/
def productDistribution : P →L[ℂ] ℂ :=
  π.productEllipticIntegral dg dt ht - (1 / 2 : ℂ) • π.productVolumeIntegral dg dt ht dq hw

/-- Preliminary geometric functional with the lattice correction restored. -/
def productConstant : P →L[ℂ] ℂ :=
  π.productDistribution dg dt ht dq hw + (1 / 2 : ℂ) • π.productOrbitalIntegral dg dt ht dq hw

theorem productEllipticIntegral_tensor (f g : π.GroupSchwartz ζ) :
    π.productEllipticIntegral dg dt ht (π.schwartzTensor f g) = ellipticTerm F dg f g := by
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  rw [productEllipticIntegral_apply, integral_prod _
    ((π.continuousDensity_productElliptic dg dt ht).integrable (π.schwartzTensor f g)), ellipticTerm]
  simp only [productElliptic, schwartzTensor_apply, integral_const_mul]

theorem productDistribution_tensor (f g : π.GroupSchwartz ζ) :
    π.productDistribution dg dt ht dq hw (π.schwartzTensor f g) =
      π.schwartzDistribution dg dt dq (f,g) := by
  rw [π.schwartzDistribution_eq_volumeGeometricSide dg dt ht dq hw (f,g), volumeGeometricSide,
    (π.volumeOrbital_integral dg dt ht dq hw (f,g)).2]
  simp only [productDistribution, _root_.sub_apply, _root_.smul_apply,
    smul_eq_mul, productEllipticIntegral_tensor, productVolumeIntegral_apply]
  rfl

theorem productConstant_tensor (f g : π.GroupSchwartz ζ) :
    π.productConstant dg dt ht dq hw (π.schwartzTensor f g) = π.schwartzConstant dg dt dq (f,g) := by
  simp only [productConstant, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, productDistribution_tensor, productOrbitalIntegral_apply, schwartzDistribution,
    (π.orbitalProduct_integral dg dt ht dq hw (f,g)).2]
  exact sub_add_cancel _ _

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer
