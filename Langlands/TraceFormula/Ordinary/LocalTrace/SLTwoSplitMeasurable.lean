import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoGroupKernel
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! # Measurability of the split orbital density on SL₂ -/

noncomputable section

open Matrix MeasureTheory Metric ComplexConjugate Filter Topology
open scoped Pointwise ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

variable {F : Type*} [NontriviallyNormedField F] [LocallyCompactSpace F]

/-- The additive Haar scaling factor depends only on the given field norm. -/
theorem normalizedAbs_eq_of_norm_eq {x y : F} (h : ‖x‖ = ‖y‖) :
    normalizedAbs F x = normalizedAbs F y := by
  by_cases hx : x = 0
  · have hy : y = 0 := norm_eq_zero.mp (h.symm.trans (by simp [hx]))
    rw [hx, hy]
  have hy : y ≠ 0 := norm_ne_zero_iff.mp (h ▸ norm_ne_zero_iff.mpr hx)
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  let μ : Measure F := Measure.addHaar
  let B := closedBall (0 : F) 1
  have hp : μ B ≠ 0 := (Measure.measure_pos_of_mem_nhds μ (closedBall_mem_nhds (0 : F) one_pos)).ne'
  have hf : μ B ≠ ∞ := (isCompact_closedBall _ _).measure_lt_top.ne
  have he : (Units.mk0 x hx) • B = (Units.mk0 y hy) • B := by
    change x • closedBall (0 : F) 1 = y • closedBall (0 : F) 1
    rw [smul_unitClosedBall, smul_unitClosedBall, h]
  simp only [normalizedAbs, dite_eq_right hx, dite_eq_right hy]
  congr 1
  apply ENNReal.coe_injective
  rw [distribHaarChar_eq_div hp hf, distribHaarChar_eq_div hp hf, he]

variable [IsUltrametricDist F]

theorem measurable_normalizedAbs [MeasurableSpace F] [BorelSpace F] :
    Measurable (normalizedAbs F) := by
  apply measurable_of_continuousOn_compl_singleton (0 : F)
  intro x hx
  have hn := norm_ne_zero_iff.mpr (show x ≠ 0 from hx)
  apply ContinuousAt.continuousWithinAt
  apply tendsto_const_nhds.congr'
  filter_upwards [(IsUltrametricDist.isOpen_sphere (0 : F) hn).eventually_mem (by simp)] with y hy
  exact normalizedAbs_eq_of_norm_eq (by simpa only [mem_sphere, dist_zero_right] using hy.symm)

local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)

/-- The split conjugacy map on `M × G/M`. -/
def splitConjugacy (p : diagonal F × Q) : G := p.2.out * p.1.val * p.2.out⁻¹

omit [LocallyCompactSpace F] [IsUltrametricDist F] in
theorem continuous_splitConjugacy : Continuous (splitConjugacy (F := F)) := by
  have hq := QuotientGroup.isOpenQuotientMap_mk (N := diagonal F)
  rw [← (IsOpenQuotientMap.id.prodMap hq).continuous_comp_iff]
  have he : splitConjugacy ∘ Prod.map id (QuotientGroup.mk (s := diagonal F)) =
      fun p : diagonal F × G => p.2 * p.1.val * p.2⁻¹ := by
    funext p
    obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul (diagonal F) p.2
    simp only [Function.comp_apply, splitConjugacy, Prod.map_fst, Prod.map_snd, id_eq, ha]
    have hc : a.val * p.1.val = p.1.val * a.val := congrArg Subtype.val (diagonal_mul_comm a p.1)
    rw [mul_assoc p.2 a.val p.1.val, hc]
    group
  rw [he]
  fun_prop

omit [LocallyCompactSpace F] [IsUltrametricDist F] in
theorem continuous_orbitalDensity {f₁ f₂ : G → ℂ} (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
    Continuous (fun z : diagonal F × Q × Q => orbitalDensity f₁ f₂ z.1 z.2) := by
  have hc := continuous_splitConjugacy (F := F)
  change Continuous (fun z : diagonal F × Q × Q => f₁ (splitConjugacy (z.1, z.2.1)) *
    conj (f₂ (splitConjugacy (z.1, z.2.2))))
  fun_prop

variable [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]

theorem measurable_splitDensity {f₁ f₂ : G → ℂ} (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
    Measurable (splitDensity f₁ f₂) := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have := secondCountable_group (F := F)
  have : OpensMeasurableSpace Q :=
    opensMeasurableSpace_iff_forall_measurableSet.mpr fun _ hs =>
      (hs.preimage QuotientGroup.continuous_mk).measurableSet
  have hd : Continuous (fun t : diagonal F => discriminant F t) := by
    simp only [discriminant, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
    fun_prop
  exact (Complex.continuous_ofReal.measurable.comp
    (measurable_normalizedAbs.comp (hd.measurable.comp measurable_fst))).mul
    (continuous_orbitalDensity h₁ h₂).measurable

theorem measurable_splitDensity_mul {f₁ f₂ : G → ℂ} (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Measurable (fun z => splitDensity f₁ f₂ z *
      (orbitalWeight (volumeWeight F (ENNReal.ofReal ℓ⁻¹ • volume)) z.2 : ℂ)) := by
  have := secondCountable_group (F := F)
  have : OpensMeasurableSpace Q :=
    opensMeasurableSpace_iff_forall_measurableSet.mpr fun _ hs =>
      (hs.preimage QuotientGroup.continuous_mk).measurableSet
  exact (measurable_splitDensity h₁ h₂).mul (Complex.continuous_ofReal.measurable.comp
    ((continuous_orbitalVolume (F := F) hℓ).measurable.comp measurable_snd))

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
