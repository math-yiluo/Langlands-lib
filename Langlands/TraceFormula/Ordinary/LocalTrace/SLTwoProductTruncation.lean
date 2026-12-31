import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoProductDensity
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoProductKernel

/-! # Fixed-cutoff unfolding and the asymptotic constant on the full two-copy space -/

noncomputable section

open Matrix MeasureTheory Filter
open scoped Topology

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
local notation "u" => TruncationData.truncation (SLTwo.truncationData F)
local notation "μe" => Measure.prod (dg.restrict (ellipticSet F)) dg
local notation "μs" => dt.prod (dq.prod dq)
local notation "v" => orbitalWeight (volumeWeight F (ENNReal.ofReal (π.step)⁻¹ • volume))
local notation "err" T => orbitalWeight (fun x y : G => torusError dt π.step x y T)

/-- Every character of the finite center is smooth. -/
def smoothCenter (ξ : Subgroup.center G →* Circle) : Hecke.SmoothUnitaryCharacter (Subgroup.center G) := by
  have : Finite (Subgroup.center G) := by
    let e := SpecialLinearGroup.center_equiv_rootsOfUnity (n := Fin 2) (R := F)
    have : NeZero (max (Fintype.card (Fin 2)) 1) := ⟨by simp⟩
    exact Finite.of_injective e e.injective
  exact ⟨ξ,IsLocallyConstant.of_discrete _⟩

include ht in
theorem continuousDensity_ellipticCutoff (T : lattice F) :
    ContinuousDensity μe (fun (h : P) (z : G × G) => π.productElliptic h z * u T z.2) := by
  have := secondCountable_group (F := F)
  unfold productElliptic
  refine π.continuousDensity_product (r := 5) ?_ ?_
  · intro h
    have hc := π.continuous_productSchwartz h
    have hu := continuous_truncation (F := F) T
    fun_prop
  have hi := π.integrable_elliptic_radial dg dt ht
  have he : (fun z : G × G => π.radialDecay 5 z.1 * π.radialDecay 5 (z.2⁻¹ * z.1 * z.2) *
      ‖u T z.2‖) = (Prod.snd ⁻¹' (SLTwo.truncationData F).truncationSet T).indicator
        (fun z => π.radialDecay 5 z.1 * π.radialDecay 5 (z.2⁻¹ * z.1 * z.2)) := by
    funext z
    classical
    simp only [TruncationData.truncation_apply, Set.indicator_apply, Set.mem_preimage]
    split <;> simp
  rw [he]
  exact hi.indicator ((isCompact_truncationSet T).measurableSet.preimage measurable_snd)

/-- Elliptic term with the Cartan cutoff in the conjugating variable. -/
def productEllipticCutoff (T : lattice F) : P →L[ℂ] ℂ :=
  π.productIntegral (μ := μe) (x := Prod.fst) (y := fun z => z.2⁻¹ * z.1 * z.2)
    (a := fun z => u T z.2) (π.continuousDensity_ellipticCutoff dg dt ht T)

include ht hw in
theorem continuousDensity_productError (T : lattice F) :
    ContinuousDensity μs (fun (h : P) (z : D) => π.productSplit h z * ((err T) z.2 : ℂ)) := by
  have := secondCountable_group (F := F)
  have : OpensMeasurableSpace Q :=
    opensMeasurableSpace_iff_forall_measurableSet.mpr fun _ hs =>
      (hs.preimage QuotientGroup.continuous_mk).measurableSet
  refine π.continuousDensity_productSplit_mul dg dt ht dq hw _
    (Complex.continuous_ofReal.measurable.comp
      ((continuous_orbitalError π.step_pos dt T).measurable.comp measurable_snd)) ?_
  intro z
  have hn : 0 ≤ (err T) z.2 := (torusError_bounds π.step_pos π.generates dt ht _ _ T).1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn]
  exact (torusError_le_volumeWeight π.step_pos π.generates dt ht _ _ T).trans
    (le_add_of_nonneg_left zero_le_one)

/-- The split error after removing the affine terms of the torus window. -/
def productError (T : lattice F) : P →L[ℂ] ℂ :=
  π.productIntegral (μ := μs)
    (x := fun z => splitConjugacy (z.1,z.2.1)) (y := fun z => splitConjugacy (z.1,z.2.2))
    (a := fun z => (normalizedAbs F (discriminant F z.1) : ℂ) * ((err T) z.2 : ℂ)) (by
      simp_rw [← mul_assoc, mul_comm _ (Complex.ofReal (normalizedAbs _ _))]
      exact π.continuousDensity_productError dg dt ht dq hw T)

theorem productError_apply (h : P) (T : lattice F) :
    π.productError dg dt ht dq hw T h = ∫ z, π.productSplit h z * ((err T) z.2 : ℂ) ∂μs := by
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only [productSplit]
  ac_rfl

/-- Split term at finite cutoff, assembled as a continuous linear functional. -/
def productSplitCutoff (T : lattice F) : P →L[ℂ] ℂ :=
  (2 / (π.step : ℂ) * |(T : ℝ)|) • π.productOrbitalIntegral dg dt ht dq hw +
    (π.productOrbitalIntegral dg dt ht dq hw - π.productVolumeIntegral dg dt ht dq hw) +
    π.productError dg dt ht dq hw T

theorem productSplitCutoff_apply (h : P) (T : lattice F) :
    π.productSplitCutoff dg dt ht dq hw T h = ∫ z, π.productSplit h z * orbitalCutoff dt T z.2 ∂μs := by
  have hf := (π.continuousDensity_productSplit dg dt ht dq hw).integrable h
  have hv := (π.continuousDensity_productVolume dg dt ht dq hw).integrable h
  have hi := (π.continuousDensity_productError dg dt ht dq hw T).integrable h
  have he : (fun z => π.productSplit h z * orbitalCutoff dt T z.2) =
      fun z => π.productSplit h z * (2 / (π.step : ℂ) * |(T : ℝ)|) +
      (π.productSplit h z - π.productSplit h z * (v z.2 : ℂ)) +
        π.productSplit h z * ((err T) z.2 : ℂ) := by
    funext z
    have he' := integral_torusCutoff_decomposition dt π.step z.2.1.out⁻¹ z.2.2.out⁻¹ T
    rw [inv_inv] at he'
    simp only [orbitalCutoff, he', orbitalWeight, mul_add, mul_sub, mul_one]
  have hmain : Integrable (fun z => π.productSplit h z * (2 / (π.step : ℂ) * |(T : ℝ)|) +
      (π.productSplit h z - π.productSplit h z * (v z.2 : ℂ))) μs :=
    (hf.mul_const _).add (hf.sub hv)
  rw [he, integral_add hmain hi,
    integral_add (hf.mul_const _) (hf.sub' hv), integral_sub hf hv, integral_mul_const]
  simp only [productSplitCutoff, _root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul,
    productOrbitalIntegral_apply, productVolumeIntegral_apply, productError_apply]
  rw [mul_comm (2 / _ * _)]

/-- The unfolded geometric integral at a fixed lattice point. -/
def productUnfolded (T : lattice F) : P →L[ℂ] ℂ :=
  π.productEllipticCutoff dg dt ht T + (1 / 2 : ℂ) • π.productSplitCutoff dg dt ht dq hw T

include ht hw in
theorem productSplitCutoff_hasConstantTerm (h : P) :
    (∀ T, Integrable (fun z => π.productSplit h z * orbitalCutoff dt T z.2) μs) ∧
    HasConstantTerm (lattice F) (regionFilter (lattice F) root 1)
      (fun T => π.productSplitCutoff dg dt ht dq hw T h)
      (π.productOrbitalIntegral dg dt ht dq hw h - π.productVolumeIntegral dg dt ht dq hw h) := by
  have := secondCountable_group (F := F)
  have : OpensMeasurableSpace Q :=
    opensMeasurableSpace_iff_forall_measurableSet.mpr fun _ hs =>
      (hs.preimage QuotientGroup.continuous_mk).measurableSet
  simp_rw [productSplitCutoff_apply, productOrbitalIntegral_apply, productVolumeIntegral_apply]
  exact orbitalCutoff_hasConstantTerm dt ht π.step_pos π.generates (p := fun z : D => z.2)
    continuous_snd ((π.continuousDensity_productSplit dg dt ht dq hw).integrable h)
    ((π.continuousDensity_productVolume dg dt ht dq hw).integrable h) one_pos (by norm_num)

/-- Extend finite-cutoff unfolding by density at each fixed parameter. -/
theorem productCutoffIntegral_eq_unfolded (T : lattice F) :
    π.productCutoffIntegral (ζ := ζ) dg T = π.productUnfolded dg dt ht dq hw T := by
  apply π.eq_of_heckePair (ω := smoothCenter ζ)
  intro a b
  let f := π.groupHeckeInclusion a
  let g := π.groupHeckeInclusion b
  change π.productCutoffIntegral dg T (π.schwartzTensor f g) =
    π.productUnfolded dg dt ht dq hw T (π.schwartzTensor f g)
  rw [← (π.productTruncatedKernel_integral dg (π.schwartzTensor f g) T).2,
    productTruncatedKernel_tensor,
    π.truncatedKernel_eq_unfolded dg dt ht dq hw (f,g) T
      ((π.productSplitCutoff_hasConstantTerm dg dt ht dq hw (π.schwartzTensor f g)).1 T)]
  simp only [productUnfolded, _root_.add_apply, _root_.smul_apply, smul_eq_mul, productSplitCutoff_apply]
  rfl

theorem productTruncatedKernel_eq_unfolded (h : P) (T : lattice F) :
    π.productTruncatedKernel dg h T = π.productUnfolded dg dt ht dq hw T h := by
  rw [(π.productTruncatedKernel_integral dg h T).2, π.productCutoffIntegral_eq_unfolded dg dt ht dq hw]

theorem tendsto_productEllipticCutoff (h : P) :
    Tendsto (fun T => π.productEllipticCutoff dg dt ht T h) (regionFilter (lattice F) root 1)
      (𝓝 (π.productEllipticIntegral dg dt ht h)) := by
  let g := fun (T : lattice F) (z : G × G) => π.productElliptic h z * u T z.2
  have hi := (π.continuousDensity_productElliptic dg dt ht).integrable h
  have hg (T : lattice F) : Integrable (g T) μe :=
    (π.continuousDensity_ellipticCutoff dg dt ht T).integrable h
  have hb (T : lattice F) (z : G × G) : ‖g T z‖ ≤ ‖π.productElliptic h z‖ := by
    unfold g
    rw [TruncationData.truncation_apply]
    split <;> simp
  have hl (z : G × G) : Tendsto (fun T => g T z) (regionFilter (lattice F) root 1)
      (𝓝 (π.productElliptic h z)) := by
    have hn : Tendsto (fun T : lattice F => ‖(T : ℝ)‖) (regionFilter (lattice F) root 1) atTop :=
      tendsto_comap.mono_left inf_le_left
    apply tendsto_const_nhds.congr'
    filter_upwards [hn.eventually (eventually_subset_truncationSet (isCompact_singleton
      (x := z.2)))] with T hT
    have hm : z.2 ∈ (SLTwo.truncationData F).truncationSet T := by
      simpa only [mem_truncationSet_iff_radius, Real.norm_eq_abs, abs_abs] using
        hT (Set.mem_singleton z.2)
    simp only [g, TruncationData.truncation_apply, ite_eq_left hm, mul_one]
  have : (regionFilter (lattice F) root 1).IsCountablyGenerated := by
    unfold regionFilter
    infer_instance
  rw [productEllipticIntegral_apply]
  exact tendsto_integral_filter_of_dominated_convergence (F := g)
    (fun z => ‖π.productElliptic h z‖) (Eventually.of_forall fun T => (hg T).aestronglyMeasurable)
    (Eventually.of_forall fun T => ae_of_all _ (hb T)) hi.norm (ae_of_all _ hl)

/-- The preliminary geometric functional is the actual constant coefficient
of the truncated diagonal on every two-copy test. -/
theorem productTruncatedKernel_hasConstantTerm (h : P) {δ : ℝ} (hδ : 0 < δ) :
    HasConstantTerm (lattice F) (regionFilter (lattice F) root δ)
      (fun T => π.productTruncatedKernel dg h T) (π.productConstant dg dt ht dq hw h) := by
  have hc : HasConstantTerm (lattice F) (regionFilter (lattice F) root 1)
      (fun T => π.productEllipticCutoff dg dt ht T h) (π.productEllipticIntegral dg dt ht h) := by
    refine ⟨affineWeight _ 0 (π.productEllipticIntegral dg dt ht h), ?_, affineWeight_constantTerm ..⟩
    simpa only [affineWeight_eval, zero_mul, zero_add, sub_self] using
      (π.tendsto_productEllipticCutoff dg dt ht h).sub_const (π.productEllipticIntegral dg dt ht h)
  have hs := (π.productSplitCutoff_hasConstantTerm dg dt ht dq hw h).2
  obtain ⟨E,hE,he⟩ := hc.add (hs.smul (1 / 2))
  simp_rw [π.productTruncatedKernel_eq_unfolded dg dt ht dq hw]
  refine ⟨E, hE.mono_left (regionFilter_le_one _ hδ), ?_⟩
  rw [he]
  simp only [productConstant, productDistribution, _root_.add_apply, _root_.sub_apply,
    _root_.smul_apply, smul_eq_mul]
  ring

/-- Removing the integrated unweighted split product from the selected constant
recovers the signed volume formula on all product tests. -/
theorem productDistribution_eq_correctedConstant
    (hU : UniqueConstantTerm (lattice F) (regionFilter (lattice F) root 1))
    (h : P) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2) :
    π.productDistribution dg dt ht dq hw h =
      constantTerm (lattice F) (regionFilter (lattice F) root δ)
        (fun T => π.productTruncatedKernel dg h T) -
      (1 / 2 : ℂ) * ∫ z, π.productSplit h z ∂μs := by
  have hu : UniqueConstantTerm (lattice F) (regionFilter (lattice F) root δ) := by
    rw [regionFilter_eq_one _ hδ hδ']
    exact hU
  rw [constantTerm_eq hu (π.productTruncatedKernel_hasConstantTerm dg dt ht dq hw h hδ)]
  simp only [productConstant, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    productOrbitalIntegral_apply, add_sub_cancel_right]

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer
