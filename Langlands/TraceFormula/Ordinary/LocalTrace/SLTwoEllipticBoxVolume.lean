import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoEllipticEntries
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoWidthVolume
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoGapLog

/-! # A product bound for the volume of an elliptic box -/

noncomputable section

open Matrix MeasureTheory Metric
open scoped Pointwise ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo

private theorem translate_bound {X H : Type*} [MeasurableSpace X] [Group H]
    [MeasurableSpace H] [MeasurableMul₂ H] (dg : Measure H) [dg.IsMulLeftInvariant] [SFinite dg]
    (μ : Measure X) [SFinite μ] {A : Set X} {s t : Set H} {r : ℝ≥0∞}
    (hA : MeasurableSet A) (hp : μ A ≠ 0) (hf : μ A ≠ ∞)
    (hs : MeasurableSet s) (ht : MeasurableSet t) {f : X → H} (hm : Measurable f)
    (h : ∀ u ∈ A, ∀ x, f u * x ∈ s → x ∈ t)
    (hb : ∀ x ∈ t, μ {u | u ∈ A ∧ f u * x ∈ s} ≤ μ A * r) : dg s ≤ r * dg t := by
  let D := {p : X × H | p.1 ∈ A ∧ f p.1 * p.2 ∈ s}
  have hD : MeasurableSet D := (hA.preimage measurable_fst).inter
    (hs.preimage ((hm.comp measurable_fst).mul measurable_snd))
  have h₁ : μ A * dg s = (μ.prod dg) D := by
    rw [Measure.prod_apply hD, mul_comm, ← setLIntegral_const, ← lintegral_indicator hA]
    apply lintegral_congr
    intro u
    by_cases hu : u ∈ A
    · rw [Set.indicator_of_mem hu]
      simp only [D, Set.preimage_ofPred_eq, and_iff_right hu]
      exact (measure_preimage_mul dg (f u) s).symm
    · simp [D, hu]
  have h₂ : (μ.prod dg) D ≤ μ A * (r * dg t) := by
    rw [Measure.prod_apply_symm hD, ← mul_assoc, ← setLIntegral_const, ← lintegral_indicator ht]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ t
    · rw [Set.indicator_of_mem hx]
      exact hb x hx
    · rw [Set.indicator_of_notMem hx]
      have he : (fun u => (u,x)) ⁻¹' D = ∅ := Set.eq_empty_of_forall_notMem
        (fun u hu => hx (h u hu.1 x hu.2))
      change μ ((fun u => (u,x)) ⁻¹' D) ≤ 0
      rw [he, measure_empty]
  have e := mul_le_mul_right (h₁.le.trans h₂) (μ A)⁻¹
  simpa only [← mul_assoc, ENNReal.inv_mul_cancel hp hf, one_mul] using e

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
local notation "G" => SpecialLinearGroup (Fin 2) F

/-- The part of the elliptic box restriction involving only the first diagonal entry. -/
def signRegion (R ε : ℝ) : Set G :=
  {x | cartanRadius x ≤ R ∧ (‖x.val 0 0 - 1‖ ≤ ε ∨ ‖x.val 0 0 - -1‖ ≤ ε)}

omit [IsUltrametricDist F] in
theorem isClosed_signRegion (R ε : ℝ) : IsClosed (signRegion (F := F) R ε) :=
  (isClosed_le continuous_cartanRadius continuous_const).inter
    ((isClosed_le (show Continuous (fun x : G => ‖x.val 0 0 - 1‖) by fun_prop) continuous_const).union
      (isClosed_le (show Continuous (fun x : G => ‖x.val 0 0 - -1‖) by fun_prop) continuous_const))

omit [IsUltrametricDist F] in
theorem isClosed_ellipticBox (R ε : ℝ) : IsClosed (ellipticBox (F := F) R ε) :=
  (isClosed_le continuous_cartanRadius continuous_const).inter
    ((isClosed_le (show Continuous (fun x : G => ‖x.val 1 0‖) by fun_prop) continuous_const).inter
      ((isClosed_le (show Continuous (fun x : G => ‖x.val 0 0 - 1‖) by fun_prop) continuous_const).union
        (isClosed_le (show Continuous (fun x : G => ‖x.val 0 0 - -1‖) by fun_prop) continuous_const)))

private theorem norm_of_signRegion {R ε : ℝ} (hε : ε < 1) {x : G} (hx : x ∈ signRegion R ε) :
    ‖x.val 0 0‖ = 1 := by
  have h (a : F) (ha : ‖a‖ = 1) (he : ‖x.val 0 0 - a‖ ≤ ε) : ‖x.val 0 0‖ = 1 := by
    have e := he.trans_lt hε
    rw [← sub_add_cancel (x.val 0 0) a,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (e.ne.trans_eq ha.symm), ha, max_eq_right e.le]
  exact hx.2.elim (h 1 norm_one) (h (-1) (by simp))

variable [LocallyCompactSpace F] [MeasurableSpace (SpecialLinearGroup (Fin 2) F)]
  [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]

/-- Averaging over the compact integral part of the lower root group estimates the
small lower-left entry independently of the diagonal condition. -/
theorem measure_ellipticBox_le_signRegion (R : ℝ) {a : F} (ha : a ≠ 0) (ha' : ‖a‖ < 1) :
    dg (ellipticBox R ‖a‖) ≤ ENNReal.ofReal (normalizedAbs F (a^4)) * dg (signRegion R ‖a‖) := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  let : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  let μ : Measure F := Measure.addHaar
  let B := closedBall (0 : F) 1
  have hp : μ B ≠ 0 := (Measure.measure_pos_of_mem_nhds μ (closedBall_mem_nhds (0 : F) one_pos)).ne'
  have hf : μ B ≠ ∞ := (isCompact_closedBall _ _).measure_lt_top.ne
  refine translate_bound dg μ measurableSet_closedBall hp hf (isClosed_ellipticBox _ _).measurableSet
    (isClosed_signRegion _ _).measurableSet continuous_lowerShear.measurable ?_ ?_
  · intro u hu x hx
    have he : (lowerShear u * x).val 0 0 = x.val 0 0 := by
      change ((lowerShear u).val * x.val) 0 0 = _
      simp [Matrix.mul_apply, Fin.sum_univ_two, lowerShear]
    have hk := (lowerShear_mem_integral u).mpr (by simpa using hu)
    exact ⟨(cartanRadius_mul_left x hk).symm.le.trans hx.1, by rw [← he]; exact hx.2.2⟩
  · intro x hx
    have hn := norm_of_signRegion ha' hx
    have hx0 : x.val 0 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
    rw [normalizedAbs, dite_eq_right (pow_ne_zero 4 ha), ENNReal.ofReal_coe_nnreal,
      mul_comm, distribHaarChar_mul]
    change _ ≤ μ ((a ^ 4) • closedBall (0 : F) 1)
    rw [smul_unitClosedBall, norm_pow, ← measure_preimage_add_right μ (x.val 1 0 / x.val 0 0)
      (closedBall 0 (‖a‖ ^ 4))]
    apply measure_mono
    intro u hu
    have he : (lowerShear u * x).val 1 0 = (u + x.val 1 0 / x.val 0 0) * x.val 0 0 := by
      change ((lowerShear u).val * x.val) 1 0 = _
      simp [Matrix.mul_apply, Fin.sum_univ_two, lowerShear, add_mul, div_mul_cancel₀ _ hx0]
    rw [Set.mem_preimage, mem_closedBall, dist_zero_right]
    have h := hu.2.2.1
    rwa [he, norm_mul, hn, mul_one] at h

/-- Averaging over the diagonal units gives geometric decay for the two signs. -/
theorem measure_signRegion_le (T : ℝ) {b : F} (hb : 0 < ‖b‖) (hb' : ‖b‖ < 1) (n : ℕ) :
    dg (signRegion (Real.exp |T|) (‖b‖^(n+1))) ≤
      ENNReal.ofReal (2 * (1/2 : ℝ)^n) * dg ((truncationData F).truncationSet T) := by
  obtain ⟨dt, hdt, ht, _⟩ := exists_normalized_weil dg
  have := locallyCompact_group (F := F)
  have := secondCountable_group (F := F)
  have := sigmaFinite_diagonal dt
  let U := {t : diagonal F | ‖t.val.val 0 0‖ = 1}
  have hu : MeasurableSet U := (isClosed_eq
    (show Continuous (fun t : diagonal F => ‖t.val.val 0 0‖) by fun_prop) continuous_const).measurableSet
  refine translate_bound dg dt hu (by rw [show dt U = 1 from ht]; exact one_ne_zero)
    (by rw [show dt U = 1 from ht]; exact ENNReal.one_ne_top)
    (isClosed_signRegion _ _).measurableSet (isClopen_truncationSet _).isClosed.measurableSet
    (f := fun t => t.val) measurable_subtype_coe ?_ ?_
  · intro t htu x hx
    have hK : t.val ∈ integral F := by
      change t.val ∈ (integral F : Set G)
      rw [← truncationSet_zero, mem_truncationSet_iff_radius, cartanRadius_diagonal, height,
        show ‖t.val.val 0 0‖ = 1 from htu, Real.log_one]
    rw [mem_truncationSet_iff_radius, ← cartanRadius_mul_left x hK]
    exact hx.1
  · intro x _
    rw [show dt U = 1 from ht, one_mul]
    have hm (c : F) (hc : ‖c‖ = 1) :
        dt {t : diagonal F | t ∈ U ∧ ‖(t.val * x).val 0 0 - c‖ ≤ ‖b‖ ^ (n+1)} ≤
          ENNReal.ofReal ((1/2 : ℝ)^n) := by
      by_cases hx : x.val 0 0 = 0
      · have he : {t : diagonal F | t ∈ U ∧ ‖(t.val * x).val 0 0 - c‖ ≤ ‖b‖ ^ (n+1)} = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          intro t h
          have e : (t.val * x).val 0 0 = 0 := by
            change (t.val.val * x.val) 0 0 = _
            simp [Matrix.mul_apply, Fin.sum_univ_two, hx, t.property.1]
          have hle := h.2
          rw [e, zero_sub, norm_neg, hc] at hle
          exact not_le.mpr (pow_lt_one₀ hb.le hb' (Nat.succ_ne_zero n)) hle
        rw [he, measure_empty]
        exact bot_le
      have hball : dt (diagonalBall c b n) ≤ ENNReal.ofReal ((1/2 : ℝ)^n) := by
        have hf := (lt_of_le_of_lt (measure_diagonalBall_le hc hb' dt ht n) ENNReal.one_lt_top).ne
        exact (ENNReal.ofReal_toReal hf).symm.le.trans
          (ENNReal.ofReal_le_ofReal (measureReal_diagonalBall_le hc hb hb' dt ht n))
      apply le_trans _ hball
      let a := diagUnit (Units.mk0 _ hx)
      rw [← measure_preimage_mul dt a (diagonalBall c b n)]
      apply measure_mono
      intro t h
      have e : (a*t).val.val 0 0 = (t.val*x).val 0 0 := by
        change (a.val.val * t.val.val) 0 0 = (t.val.val * x.val) 0 0
        simp [a, diagUnit, Matrix.mul_apply, Fin.sum_univ_two, t.property.1, mul_comm]
      change ‖(a*t).val.val 0 0 - c‖ ≤ _
      rw [e]
      exact h.2
    rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
      (add_le_add (hm 1 norm_one) (hm (-1) (by simp))))
    intro t h
    exact h.2.2.elim (fun h' => Or.inl ⟨h.1, h'⟩) (fun h' => Or.inr ⟨h.1, h'⟩)

/-- The two independent savings in the section volume, for all geometric scales. -/
theorem measure_ellipticBox_le (T : ℝ) {b : F} (hb : 0 < ‖b‖) (hb' : ‖b‖ < 1) (n : ℕ) :
    dg (ellipticBox (Real.exp |T|) (‖b‖^(n+1))) ≤
      ENNReal.ofReal (normalizedAbs F ((b^(n+1))^4)) *
        (ENNReal.ofReal (2 * (1/2 : ℝ)^n) * dg ((truncationData F).truncationSet T)) := by
  have h := measure_ellipticBox_le_signRegion dg (Real.exp |T|)
    (pow_ne_zero (n+1) (norm_pos_iff.mp hb)) (by rw [norm_pow]; exact pow_lt_one₀ hb.le hb' (Nat.succ_ne_zero n))
  rw [norm_pow] at h
  exact h.trans (mul_le_mul_right (measure_signRegion_le dg T hb hb' n) _)

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo
