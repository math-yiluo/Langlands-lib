import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoWidthVolume

/-! # Compact and lower unipotent coordinates on the diagonal quotient -/

noncomputable section
set_option autoImplicit false

open Matrix MeasureTheory Metric
open scoped ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "K" => (integral F : Set G)
local notation "Q" => (G ⧸ diagonal F)

/-- The lower unipotent coordinate, with the compact factor on the left. -/
def lowerCoordinates (p : G × F) : G := p.1 * lowerShear p.2

/-- Passage to the diagonal quotient in lower coordinates. -/
def lowerQuotient (p : G × F) : Q := QuotientGroup.mk (lowerCoordinates p)

theorem continuous_lowerCoordinates : Continuous (lowerCoordinates (F := F)) :=
  continuous_fst.mul (continuous_lowerShear.comp continuous_snd)

theorem continuous_lowerQuotient : Continuous (lowerQuotient (F := F)) :=
  QuotientGroup.continuous_mk.comp continuous_lowerCoordinates

variable [IsUltrametricDist F]

theorem quotientWidth_lowerQuotient {k : G} (hk : k ∈ integral F) (v : F) :
    quotientWidth (lowerQuotient (k,v)) = Real.log (max ‖v‖ 1) := by
  have h : k * lowerShear v * lowerShear (-v) ∈ integral F := by simpa using hk
  have hx := (mem_heightSlice_iff_shear _).mpr ⟨_, h⟩
  rw [← Real.log_exp (quotientWidth _), lowerQuotient, lowerCoordinates,
    exp_quotientWidth_of_mem hx, radius_of_shear_mem h, norm_neg]

variable [LocallyCompactSpace F] [MeasurableSpace F] [BorelSpace F]

/-- Additive Haar measure giving the integral unipotents mass one. -/
def rootMeasure : Measure F := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  let B : TopologicalSpace.PositiveCompacts F :=
    ⟨⟨closedBall (0 : F) 1, isCompact_closedBall _ _⟩,
      ⟨0, mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 one_pos)⟩⟩
  exact Measure.addHaarMeasure B

instance rootMeasure_isAddHaarMeasure : (rootMeasure (F := F)).IsAddHaarMeasure := by
  unfold rootMeasure
  infer_instance

@[simp] theorem rootMeasure_closedBall : rootMeasure (closedBall (0 : F) 1) = 1 := by
  unfold rootMeasure
  exact Measure.addHaarMeasure_self

private theorem rootMeasure_fiber (x : G) :
    rootMeasure {v : F | x * lowerShear (-v) ∈ integral F} =
      (heightSlice F).indicator (fun _ => (1 : ℝ≥0∞)) x := by
  by_cases hx : x ∈ heightSlice F
  · obtain ⟨u, hu⟩ := (mem_heightSlice_iff_shear x).mp hx
    rw [Set.indicator_of_mem hx, ← rootMeasure_closedBall (F := F),
      ← measure_preimage_add_right rootMeasure u (closedBall (0 : F) 1)]
    congr 1
    ext v
    simp only [Set.mem_ofPred_eq, shear_fiber hu, Set.mem_preimage, mem_closedBall,
      dist_zero_right, show -v - u = -(v + u) by abel, norm_neg]
  · rw [Set.indicator_of_notMem hx, ← measure_empty (μ := rootMeasure (F := F))]
    congr 1
    exact Set.eq_empty_of_forall_notMem fun v hv => hx ((mem_heightSlice_iff_shear x).mpr ⟨-v,hv⟩)

variable [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]

/-- Product measure in the compact and root variables gives the restriction of
Haar measure to the height-zero slice. -/
theorem map_lowerCoordinates :
    ((dg.restrict K).prod rootMeasure).map lowerCoordinates = dg.restrict (heightSlice F) := by
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  have := rightInvariant_group dg
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have hK : MeasurableSet K := isCompact_integral.measurableSet
  have hm := (continuous_lowerCoordinates (F := F)).measurable
  ext A hA
  let S := {p : G × F | p.1 ∈ A ∧ p.1 * lowerShear (-p.2) ∈ integral F}
  have hS : MeasurableSet S := (hA.preimage measurable_fst).inter (hK.preimage
    (continuous_fst.mul (continuous_lowerShear.comp continuous_snd.neg)).measurable)
  rw [Measure.map_apply hm hA, Measure.restrict_apply hA]
  trans (dg.prod rootMeasure) S
  · rw [Measure.prod_apply_symm (hA.preimage hm), Measure.prod_apply_symm hS]
    apply lintegral_congr
    intro v
    have hmv : Measurable (fun x : G => (x,v)) := measurable_id.prodMk measurable_const
    rw [Measure.restrict_apply ((hA.preimage hm).preimage hmv),
      ← measure_preimage_mul_right dg (lowerShear v) ((fun x => (x,v)) ⁻¹' S)]
    congr 1
    ext k
    simp [lowerCoordinates, S]
  · rw [Measure.prod_apply hS, ← one_mul (dg _), ← setLIntegral_const,
      ← lintegral_indicator (hA.inter measurableSet_heightSlice)]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ A
    · rw [← Set.indicator_indicator, Set.indicator_of_mem hx]
      simpa [S, hx] using rootMeasure_fiber x
    · simp [S, hx, Set.indicator]

variable (dt : Measure (diagonal F)) [dt.IsHaarMeasure]
  (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F))

theorem measurePreserving_lowerQuotient (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
    (hw : IsWeilQuotient F dg dt dq) :
    MeasurePreserving lowerQuotient ((dg.restrict K).prod (rootMeasure (F := F))) dq := by
  have := secondCountable_group (F := F)
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have hm := (continuous_lowerCoordinates (F := F)).measurable
  refine ⟨QuotientGroup.measurable_coe.comp hm, ?_⟩
  rw [eq_sliceMeasure dg dt dq ht hw, sliceMeasure, ← map_lowerCoordinates dg,
    Measure.map_map QuotientGroup.measurable_coe hm]
  rfl

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
