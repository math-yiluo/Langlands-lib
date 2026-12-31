import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoIwasawa
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoGroupKernel
import Langlands.Analysis.Local.UnitsHaarCoordinates

/-! # The spherical function and small matrix entries on integral SL₂ -/

noncomputable section

open Matrix MeasureTheory Langlands.HarishChandraSchwartz
open scoped ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "K" => integral F

theorem isOpen_integral : IsOpen (integral F : Set G) := by
  rw [← truncationSet_zero]
  exact (isClopen_truncationSet _).isOpen

theorem diagonal_units_of_small_entry (k : K) (hs : ‖k.val.val 1 0‖ < 1) :
    ‖k.val.val 0 0‖ = 1 ∧ ‖k.val.val 1 1‖ = 1 := by
  have hd := k.val.property
  rw [det_fin_two, sub_eq_iff_eq_add] at hd
  have h : ‖k.val.val 0 1 * k.val.val 1 0‖ < ‖(1 : F)‖ := by
    rw [norm_one, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (k.property 0 1)).trans_lt hs
  have he := congrArg norm hd
  rw [norm_mul, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne',
    max_eq_left h.le, norm_one] at he
  exact ⟨le_antisymm (k.property 0 0) (he.ge.trans
    (mul_le_of_le_one_right (norm_nonneg _) (k.property 1 1))),
    le_antisymm (k.property 1 1) (he.ge.trans
    (mul_le_of_le_one_left (norm_nonneg _) (k.property 0 0)))⟩

omit [IsUltrametricDist F] in
theorem exists_rowNorm (x : G) : ∃ a : F, rowNorm F x 1 = ‖a‖ := by
  unfold rowNorm
  rcases max_choice ‖x.val 1 0‖ ‖x.val 1 1‖ with h | h <;> exact ⟨_, h⟩

variable [LocallyCompactSpace F]

theorem compactSpace_integral : CompactSpace (integral F) :=
  isCompact_iff_compactSpace.mp isCompact_integral

attribute [local instance] compactSpace_integral

variable [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]

/-- Spherical function of the standard upper Borel and integral subgroup. -/
def spherical : G → ℝ := xi upperIwasawa (upperModulus F)

theorem spherical_pos (g : G) : 0 < spherical g :=
  xi_pos upperModulus_integral isOpen_integral g

theorem continuous_spherical : Continuous (spherical (F := F)) :=
  (isLocallyConstant_xi upperModulus_integral isOpen_integral).continuous

/-- The lower left entry lies in a small ball with probability at most
its additive scale relative to the unit ball. -/
theorem smallEntry_le {c : F} (hc : ‖c‖ ≤ 1) :
    normalizedHaar (integral F) {k | ‖k.val.val 1 0‖ ≤ ‖c‖} ≤ haarScale c := by
  rcases hc.eq_or_lt with he|hlt
  · have h : haarScale c = 1 := by
      rw [haarScale, normalizedAbs_eq_of_norm_eq (he.trans (norm_one (α := F)).symm),
        normalizedAbs_one, ENNReal.ofReal_one]
    rw [h]
    exact prob_le_one
  have : LocallyCompactSpace G := locallyCompact_group
  have : SecondCountableTopology G := secondCountable_group
  let C : TopologicalSpace.PositiveCompacts G :=
    ⟨⟨integral F, isCompact_integral⟩, by rw [isOpen_integral.interior_eq]; exact ⟨1, (integral F).one_mem⟩⟩
  let dg := Measure.haarMeasure C
  have hk : dg (integral F) = 1 := Measure.haarMeasure_self
  obtain ⟨dt, hdt, ht, _⟩ := exists_normalized_weil dg
  let S := {t : diagonal F | ‖t.val.val 0 0‖ = 1}
  have hs : MeasurableSet S :=
    (isClosed_eq (show Continuous (fun t : diagonal F => ‖t.val.val 0 0‖) by fun_prop)
      continuous_const).measurableSet
  let A := {x : G | ‖x.val 1 0‖ ≤ ‖c‖}
  have ha : MeasurableSet A :=
    (isClosed_le (show Continuous (fun x : G => ‖x.val 1 0‖) by fun_prop)
      continuous_const).measurableSet
  have hr := Langlands.Analysis.restrict_eq_smul_map_normalizedHaar dg (integral F)
    isCompact_integral isOpen_integral
  rw [hk, one_smul] at hr
  change normalizedHaar (integral F) (Subtype.val ⁻¹' A) ≤ _
  rw [← Measure.map_apply measurable_subtype_coe ha, ← hr, Measure.restrict_apply ha]
  have hb := measure_pivotBox_le dg dt ht hs 1 c
  have h₁ : haarScale (1 : F) = 1 := by simpa using haarScale_unit (1 : Fˣ)
  change dt S = 1 at ht
  rw [ht, hk, h₁, one_mul, one_mul, mul_one] at hb
  refine (measure_mono ?_).trans hb
  rintro k ⟨hak, hkk⟩
  have hu := (diagonal_units_of_small_entry (⟨k, hkk⟩ : integral F)
    (lt_of_le_of_lt hak hlt)).1
  have hn : k.val 0 0 ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  refine ⟨hn, ?_, by rw [norm_one]; exact hkk 0 1, hak⟩
  change ‖(torusParameter (k.val 0 0)).val.val 0 0‖ = 1
  rw [torusParameter_fst hn]
  exact hu

namespace Uniformizer

variable (π : Uniformizer F)

theorem cartanWeight_le_spherical (g : G) : π.cartanWeight g ≤ spherical g := by
  unfold spherical xi
  have he : π.cartanWeight g = ∫ _k : integral F, π.cartanWeight g ∂normalizedHaar (integral F) := by simp
  rw [he]
  apply integral_mono (integrable_const _) (integrable_iwasawaWeight_mul upperModulus_integral isOpen_integral g)
  intro k
  dsimp only
  obtain ⟨a, ha⟩ := exists_rowNorm (k.val * g)
  have hp := norm_pos_iff.mp (ha ▸ rowNorm_pos (k.val * g) 1 : 0 < ‖a‖)
  rw [upperWeight_eq _ ha, ← normalizedAbs_inv]
  apply normalizedAbs_mono
  rw [norm_pow, norm_inv, le_inv_comm₀ (pow_pos (norm_pos_iff.mpr π.val.ne_zero) _) (norm_pos_iff.mpr hp), ← ha]
  exact (le_max_right _ _).trans ((cartanRadius_mul_left g k.property).le.trans
    ((π.mem_cartanBall _ _).mp (π.mem_cartanLevel g)))

end Uniformizer

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
