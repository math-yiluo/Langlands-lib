import Langlands.TraceFormula.Ordinary.LocalTrace.WeilSlice
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoWeil

/-! # A normalized Weil quotient for the diagonal subgroup of SL₂ -/

noncomputable section

open Matrix MeasureTheory

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F] [LocallyCompactSpace F] [IsUltrametricDist F]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)

/-- Select a single height level in each right action orbit of the diagonal group. -/
def heightSlice (F : Type*) [NontriviallyNormedField F] : Set (SpecialLinearGroup (Fin 2) F) :=
  {x | heightLower F x⁻¹ = 0}

omit [LocallyCompactSpace F] [IsUltrametricDist F] in
theorem heightLower_diagonal (t : diagonal F) (x : G) :
    heightLower F (t.val * x) = height F t + heightLower F x := by
  have ha : rowNorm F (t.val * x) 0 = ‖t.val.val 0 0‖ * rowNorm F x 0 := by
    simp [rowNorm, Matrix.mul_apply, Fin.sum_univ_two, t.property.1, norm_mul,
      mul_max_of_nonneg _ _ (norm_nonneg _)]
  have hn : t.val.val 0 0 ≠ 0 := (diagonalEquiv.symm t).ne_zero
  rw [heightLower, ha, Real.log_mul (norm_ne_zero_iff.mpr hn) (rowNorm_pos x 0).ne']
  rfl

omit [LocallyCompactSpace F] [IsUltrametricDist F] in
theorem continuous_heightLower : Continuous (heightLower F) := by
  have hc : Continuous (fun x : G => rowNorm F x 0) := by unfold rowNorm; fun_prop
  exact hc.log (fun x => (rowNorm_pos x 0).ne')

variable [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure]

omit [LocallyCompactSpace F] [IsUltrametricDist F] in
theorem measurableSet_heightSlice : MeasurableSet (heightSlice F) :=
  (isClosed_eq (continuous_heightLower.comp continuous_inv) continuous_const).measurableSet

omit [IsUltrametricDist F] [BorelSpace G] in
theorem sigmaFinite_diagonal : SigmaFinite dt := by
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  let : SecondCountableTopology Fˣ := Units.isEmbedding_val₀.secondCountableTopology
  have : SecondCountableTopology (diagonal F) :=
    (diagonalEquiv (F := F)).symm.toHomeomorph.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace (diagonal F) :=
    (diagonalEquiv (F := F)).symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  infer_instance

omit [IsUltrametricDist F] [LocallyCompactSpace F] in
theorem measure_heightSlice_fiber (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1) (y : G) :
    dt {t : diagonal F | y * t.val⁻¹ ∈ heightSlice F} = 1 := by
  have he : {t : diagonal F | y * t.val⁻¹ ∈ heightSlice F} =
      {t : diagonal F | height F t = -heightLower F y⁻¹} := by
    ext t
    simp only [heightSlice, Set.mem_ofPred_eq, _root_.mul_inv_rev, inv_inv, heightLower_diagonal,
      eq_neg_iff_add_eq_zero]
  rw [he]
  exact measure_height_eq dt ht _ ((lattice F).neg_mem (heightLower_mem _))

omit [IsUltrametricDist F] in
theorem isWeilQuotient_sliceMeasure (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1) :
    IsWeilQuotient F dg dt (sliceMeasure dg (diagonal F) (heightSlice F)) := by
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  have := sigmaFinite_diagonal dt
  have := rightInvariant_group dg
  intro φ hi
  exact integral_sliceMeasure dg dt measurableSet_heightSlice (measure_heightSlice_fiber dt ht) hi

/-- Existence of all auxiliary measures for a given group Haar measure. -/
theorem exists_normalized_weil :
    ∃ dt : Measure (diagonal F), dt.IsHaarMeasure ∧ dt {t | ‖t.val.val 0 0‖ = 1} = 1 ∧
      ∃ dq : Measure Q, IsWeilQuotient F dg dt dq := by
  obtain ⟨π⟩ := nonempty_uniformizer F
  have : LocallyCompactSpace (diagonal F) :=
    (diagonalEquiv (F := F)).symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  let K : TopologicalSpace.PositiveCompacts (diagonal F) :=
    ⟨⟨Set.range π.embedUnits, isCompact_range π.embedUnits.continuous⟩,
      by rw [π.isOpen_embedUnits.interior_eq]; exact Set.range_nonempty _⟩
  let μ := Measure.haarMeasure K
  have ht : μ {t | ‖t.val.val 0 0‖ = 1} = 1 := by rw [π.norm_set_eq]; exact Measure.haarMeasure_self
  exact ⟨μ, inferInstance, ht, _, isWeilQuotient_sliceMeasure dg μ ht⟩

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
