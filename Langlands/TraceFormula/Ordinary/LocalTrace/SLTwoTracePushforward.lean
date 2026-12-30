import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoTraceRoots
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoFieldDensity
import Langlands.Analysis.NonarchimedeanChangeOfVariables
import Langlands.Analysis.OpenBranchPushforward

/-! # Change of variables from eigenvalues to split traces -/

noncomputable section

open MeasureTheory Metric Set Langlands.HarmonicAnalysis Langlands.Analysis
open scoped ENNReal NNReal Topology

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F] [LocallyCompactSpace F]
  [IsUltrametricDist F] [MeasurableSpace F] [BorelSpace F]

/-- Absolute value of the derivative of the trace at a nonzero eigenvalue. -/
def traceJacobian (u : F) : ℝ≥0∞ := haarScale ((u - u⁻¹)*u⁻¹)

theorem measurable_traceJacobian : Measurable (traceJacobian (F := F)) := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  exact measurable_haarScale.comp (show Measurable (fun u : F => (u - u⁻¹)*u⁻¹) by fun_prop)

omit [LocallyCompactSpace F] [IsUltrametricDist F] in
theorem measurable_fieldTrace : Measurable (fieldTrace (F := F)) := by
  apply measurable_of_continuousOn_compl_singleton (0 : F)
  exact fun u hu =>
    (fieldTrace_hasStrictDerivAt (show u ≠ 0 from hu)).hasDerivAt.continuousAt.continuousWithinAt

omit [IsUltrametricDist F] in
theorem measurableSet_splitTraces : MeasurableSet (splitTraces F) := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  let S := {p : F × F | p.2 ^ 2 - p.1 * p.2 + 1 = 0}
  have hc : IsClosed S := isClosed_eq (by fun_prop) continuous_const
  have he : splitTraces F = Prod.fst '' S := by ext z; simp [splitTraces, S]
  obtain ⟨K,hK,h⟩ := (isSigmaCompact_univ.of_isClosed_subset hc (subset_univ S)).image continuous_fst
  rw [he, ← h]
  exact MeasurableSet.iUnion fun i => (hK i).measurableSet

variable (μ : Measure F) [μ.IsAddHaarMeasure]

private theorem trace_local_change {u : F} (hu : u ∈ regularEigenvalues F) :
    ∃ s : Set F, u ∈ s ∧ IsOpen s ∧ MeasurableEmbedding (fun z : s => fieldTrace z.val) ∧
      ((μ.withDensity traceJacobian).restrict s).map fieldTrace = μ.restrict (fieldTrace '' s) := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  let D (v : F) := (v-v⁻¹)*v⁻¹
  have hd : D u ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hu.2) (inv_ne_zero hu.1)
  let L : F ≃L[F] F :=
    { toFun := fun v => D u * v
      invFun := fun v => (D u)⁻¹ * v
      map_add' := fun x y => mul_add _ _ _
      map_smul' := fun c v => mul_left_comm _ _ _
      left_inv := fun v => inv_mul_cancel_left₀ hd v
      right_inv := fun v => mul_inv_cancel_left₀ hd v }
  have hder : HasStrictFDerivAt fieldTrace (L : F →L[F] F) u := by
    have hL : (L : F →L[F] F) = ContinuousLinearMap.toSpanSingleton F (D u) := by
      apply ContinuousLinearMap.ext
      intro v
      exact mul_comm _ _
    rw [hL]
    exact fieldTrace_hasStrictDerivAt hu.1
  obtain ⟨R,hR,hmap⟩ := local_map_restrict_eq_of_hasStrictFDerivAt μ L hder
  have hD : ContinuousAt D u := by
    have := hu.1
    unfold D
    fun_prop
  have hs : ∀ᶠ v in 𝓝 u, ‖D v‖ = ‖D u‖ := by
    simpa only [mem_sphere, dist_zero_right] using
      hD.eventually ((IsUltrametricDist.isOpen_sphere (0 : F) (norm_ne_zero_iff.mpr hd)).eventually_mem
        (show D u ∈ sphere 0 ‖D u‖ by simp))
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp
    (Filter.inter_mem (isOpen_regularEigenvalues.mem_nhds hu) hs)
  let B := closedBall u (min R r)
  have hB : IsOpen B := IsUltrametricDist.isOpen_closedBall u (lt_min hR hr).ne'
  have hB' : ∀ v ∈ B, v ∈ regularEigenvalues F ∧ ‖D v‖ = ‖D u‖ :=
    fun _ hv => hr' (closedBall_subset_closedBall (min_le_right R r) hv)
  obtain ⟨hbij,hpush⟩ := hmap (min R r) ⟨lt_min hR hr,min_le_left _ _⟩
  refine ⟨B,mem_closedBall_self (lt_min hR hr).le,hB,?_,?_⟩
  · let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have hcont : ContinuousOn fieldTrace B := fun v hv =>
      (fieldTrace_hasStrictDerivAt (hB' v hv).1.1).hasDerivAt.continuousAt.continuousWithinAt
    exact (hcont.domRestrict.isClosedEmbedding
      (fun x y h => Subtype.ext (hbij.injOn x.property y.property h))).measurableEmbedding
  have he : traceJacobian =ᵐ[μ.restrict B] (fun _ => haarScale (D u)) := by
    filter_upwards [ae_restrict_mem hB.measurableSet] with v hv
    exact congrArg ENNReal.ofReal (normalizedAbs_eq_of_norm_eq (hB' v hv).2)
  have hl : μ.map L = (haarScale (D u))⁻¹ • μ := by
    let a := Units.mk0 (D u) hd
    change μ.map (fun x => (a : F)*x) = (haarScale (a : F))⁻¹ • μ
    rw [map_mul_left_eq_inv_distribHaarChar, haarScale_unit, ← ENNReal.coe_inv
      (distribHaarChar_pos (A := F) (g := a)).ne']
    rfl
  rw [restrict_withDensity hB.measurableSet, withDensity_congr_ae he, withDensity_const,
    Measure.map_smul _ measurable_fieldTrace.aemeasurable, hpush, hl, Measure.restrict_smul,
    smul_smul, ENNReal.mul_inv_cancel (haarScale_ne_zero hd) (haarScale_ne_top _), one_smul]

/-- Multiplicity two from the two regular eigenvalues of a split element. -/
theorem map_traceJacobian :
    (μ.withDensity traceJacobian).map fieldTrace = (2 : ℝ≥0∞) • μ.restrict (splitTraces F) := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have h := map_restrict_eq_smul_of_locally fieldTrace measurable_fieldTrace
    (μ.withDensity traceJacobian) μ isOpen_regularEigenvalues (fun _ hu => trace_local_change μ hu)
    (by decide : 0 < (2 : ℕ)) card_fieldTrace_fiber
  have hs : μ.restrict (regularEigenvalues F) = μ := by
    rw [regularEigenvalues_eq]
    apply Measure.restrict_eq_self_of_ae_mem
    rw [ae_iff]
    simpa only [mem_compl_iff, not_not, ofPred_mem_eq] using
      (((Set.finite_singleton (-1 : F)).insert 1).insert 0 |>.measure_zero μ)
  rw [restrict_withDensity isOpen_regularEigenvalues.measurableSet, hs,
    Measure.restrict_congr_set (ae_fieldTrace_image μ)] at h
  simpa using h

/-- Additive integration with the trace Jacobian written in terms of the eigenvalue gap. -/
theorem lintegral_fieldTrace {f : F → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ u, (haarScale u)⁻¹ * (haarScale (u-u⁻¹) * f (fieldTrace u)) ∂μ) =
      2 * ∫⁻ z in splitTraces F, f z ∂μ := by
  have h := lintegral_map (μ := μ.withDensity traceJacobian) hf measurable_fieldTrace
  have ht : Measurable (fun u : F => f (fieldTrace u)) := hf.comp measurable_fieldTrace
  rw [map_traceJacobian, lintegral_smul_measure, smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ measurable_traceJacobian ht] at h
  refine Eq.trans ?_ h.symm
  apply lintegral_congr_ae
  have h0 : ∀ᵐ u ∂μ, u ≠ (0 : F) := by simp [ae_iff]
  filter_upwards [h0] with u hu
  simp only [Pi.mul_apply, traceJacobian, haarScale_mul, haarScale_inv hu]
  ac_rfl

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
