import Langlands.TraceFormula.Local.ConstantTerm.ModulusProof
import Langlands.TraceFormula.Local.ConstantTerm.Smooth
import Langlands.Analysis.BoundarylessManifoldWeightedIntegral
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.MeasureTheory.Group.Integral

/-! # Smoothness of a positive scalar with multiplicative translates -/

noncomputable section

namespace Langlands.TraceFormula.Local.ConstantTerm

open MeasureTheory Topology Langlands.Analysis Langlands.Endoscopy
open scoped Manifold ContDiff Pointwise NNReal

section Scalar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
  [LocallyCompactSpace M] [ChartedSpace H M]
  [LieGroup I ∞ M]

/-- Smoothness of a continuous positive scalar that transforms by a character. -/
theorem smooth_positive_translate (d : M → ℝ) (hc : Continuous d) (hp : ∀ x, 0 < d x)
    (ht : ∀ m x, d (m * x) * d 1 = d m * d x) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun m => (d m : ℂ)) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let ν : Measure M := Measure.haar
  let : ν.IsHaarMeasure := inferInstanceAs (Measure.haar (G := M)).IsHaarMeasure
  obtain ⟨b⟩ := (inferInstance : Nonempty (SmoothBumpFunction I (1 : M)))
  have hbi : Integrable (fun x => b x * d x) ν :=
    (b.continuous.mul hc).integrable_of_hasCompactSupport (b.hasCompactSupport.mul_right)
  let c := ∫ x, b x * d x ∂ν
  have hpos : 0 < c := integral_pos_of_integrable_nonneg_nonzero (x := 1)
    (b.continuous.mul hc) hbi (fun x => mul_nonneg b.nonneg (hp x).le)
    (by simp [(hp 1).ne'])
  have he (m : M) :
      (∫ x, b (m⁻¹ * x) * d x ∂ν) * d 1 = d m * c := by
    rw [← integral_mul_left_eq_self (fun x => b (m⁻¹ * x) * d x) m, ← integral_mul_const]
    unfold c
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [inv_mul_cancel_left, mul_assoc, ht, mul_left_comm]
  intro m₀
  obtain ⟨K, hK, h₀⟩ := exists_compact_mem_nhds m₀
  let W := K * tsupport b
  have hW : IsCompact W := hK.mul b.hasCompactSupport
  let : CompactSpace W := isCompact_iff_compactSpace.mp hW
  let η : Measure W := ν.comap Subtype.val
  have : IsFiniteMeasure η := by
    constructor
    rw [show η = ν.comap Subtype.val from rfl,
      (MeasurableEmbedding.subtype_coe hW.measurableSet).comap_apply]
    simpa using hW.measure_lt_top (μ := ν)
  let w : C(W, ℂ) := ⟨fun x => (d x : ℂ), Complex.continuous_ofReal.comp
    (hc.comp continuous_subtype_val)⟩
  let j : C(W, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : M × M → ℂ := fun p => (b (p.1⁻¹ * p.2) : ℂ)
  have hg : ContMDiff (I.prod I) 𝓘(ℝ, ℂ) ∞ g :=
    Complex.ofRealCLM.contDiff.contMDiff.comp
      (b.contMDiff.comp (contMDiff_fst.inv.mul contMDiff_snd))
  have hd := contMDiff_boundarylessWeightedIntegral I η w j I g hg
  have hmul : ContDiff ℝ ∞ (fun x : ℂ => x * ((d 1 : ℂ) * (c : ℂ)⁻¹)) :=
    contDiff_id.mul contDiff_const
  apply ContMDiffAt.congr_of_eventuallyEq (hmul.contMDiff.comp hd).contMDiffAt
  filter_upwards [h₀] with m hm
  change (d m : ℂ) = (∫ x : W, (b (m⁻¹ * x.val) : ℂ) * (d x : ℂ) ∂η) *
    ((d 1 : ℂ) * (c : ℂ)⁻¹)
  have hzero (x : M) (hx : x ∉ W) : b (m⁻¹ * x) * d x = 0 := by
    have h : m⁻¹ * x ∉ tsupport b :=
      fun h => hx ⟨m, hm, _, h, mul_inv_cancel_left _ _⟩
    rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
  simp only [← Complex.ofReal_mul, integral_complex_ofReal, η,
    integral_subtype_comap hW.measurableSet (fun x => b (m⁻¹ * x) * d x),
    setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  rw [← mul_assoc, ← Complex.ofReal_mul, he, Complex.ofReal_mul, mul_inv_cancel_right₀]
  exact_mod_cast hpos.ne'

/-- The square root of the Haar modulus in left coordinates, also for coordinates
projected from a covering group. -/
theorem smooth_root_of_left
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G]
    {X : Type*} [TopologicalSpace X] {N : Type*} [Group N] [TopologicalSpace N]
    [IsTopologicalGroup N] [MeasurableSpace N] [LocallyCompactSpace N]
    {Y : Type*} [TopologicalSpace Y] {B : TwistedSpace G X} {C : TwistedSpace N Y}
    (P : LeviChart B C) (p : M → Y) (hp : Continuous p) (ι : M → G)
    (he : ∀ m x, P.j (p (m * x)) = B.left (ι m) (P.j (p x))) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun m => (NNReal.sqrt (P.modulus (p m)) : ℂ)) := by
  let : LocallyCompactSpace Y :=
    (C.chartHomeomorph P.leviTopological (p 1)).symm.isClosedEmbedding.locallyCompactSpace
  apply smooth_positive_translate I (fun m => (NNReal.sqrt (P.modulus (p m)) : ℝ))
  · simpa only [Real.coe_sqrt, Function.comp_apply] using (P.continuous_modulus.comp hp).sqrt
  · intro m
    exact NNReal.coe_pos.mpr (NNReal.sqrt_pos.mpr (mulEquivHaarChar_pos _))
  intro m x
  -- The ratio of the two radical automorphisms realizes conjugation by ι m on U.
  let e := (P.adU (p 1)).symm.trans (P.adU (p m))
  have h (z : M) : P.adU (p (m * z)) = (P.adU (p z)).trans e := by
    have hm : P.j (p m) = B.left (ι m) (P.j (p 1)) := by simpa using he m 1
    apply ContinuousMulEquiv.ext
    intro u
    apply Subtype.ext
    change (P.adU (p (m * z)) u).val =
      (P.adU (p m) ((P.adU (p 1)).symm (P.adU (p z) u))).val
    rw [P.adU_apply, P.adU_apply, he, hm, ad_left, ad_left, ← P.adU_apply (p 1),
      ContinuousMulEquiv.apply_symm_apply, P.adU_apply]
  have hδ (z : M) : P.modulus (p (m * z)) = P.modulus (p z) * mulEquivHaarChar e := by
    unfold LeviChart.modulus
    rw [h, mulEquivHaarChar_trans]
  have h₁ := hδ 1
  rw [mul_one] at h₁
  rw [hδ, h₁, NNReal.sqrt_mul, NNReal.sqrt_mul, NNReal.coe_mul, NNReal.coe_mul]
  ring

end Scalar

end Langlands.TraceFormula.Local.ConstantTerm
