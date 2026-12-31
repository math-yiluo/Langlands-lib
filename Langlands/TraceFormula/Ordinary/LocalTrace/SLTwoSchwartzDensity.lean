import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoCartanSchwartz
import Langlands.TraceFormula.Ordinary.LocalTrace.SchwartzPassage

/-! # Continuity of the elliptic and split densities on Cartan Schwartz pairs -/

noncomputable section

open Matrix MeasureTheory ComplexConjugate
open scoped ENNReal

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
  (π : Uniformizer F) {ζ : Subgroup.center (SpecialLinearGroup (Fin 2) F) →* Circle}
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Q" => (G ⧸ diagonal F)
local notation "D" => diagonal F × Q × Q
local notation "S" => π.GroupSchwartz ζ × π.GroupSchwartz ζ
local notation "v" ℓ => orbitalWeight (volumeWeight F (ENNReal.ofReal (ℓ : ℝ)⁻¹ • volume))

/-- Control of the difference of two tensor products using the seminorm of order `r`. -/
def pairBound (r : ℕ) (f g : S) : ℝ :=
  π.groupSeminorm r (f.1 - g.1) * π.groupSeminorm r f.2 +
    π.groupSeminorm r g.1 * π.groupSeminorm r (f.2 - g.2)

theorem pairBound_self (r : ℕ) (f : S) : π.pairBound r f f = 0 := by
  simp [pairBound]

theorem continuous_pairBound (r : ℕ) (g : S) : Continuous (fun f => π.pairBound r f g) := by
  have hc := π.continuous_groupSeminorm (ζ := ζ) r
  unfold pairBound
  fun_prop

theorem norm_tensor_sub_le (r : ℕ) (f g : S) (x y : G) :
    ‖f.1 x * conj (f.2 y) - g.1 x * conj (g.2 y)‖ ≤
      π.pairBound r f g * (π.radialDecay r x * π.radialDecay r y) := by
  have hb (a b : π.GroupSchwartz ζ) :
      ‖a x * conj (b y)‖ ≤ π.groupSeminorm r a * π.groupSeminorm r b *
        (π.radialDecay r x * π.radialDecay r y) := by
    rw [norm_mul, Complex.norm_conj, mul_mul_mul_comm]
    exact mul_le_mul (π.norm_groupSchwartz_le a r x) (π.norm_groupSchwartz_le b r y)
      (norm_nonneg _) ((norm_nonneg _).trans (π.norm_groupSchwartz_le a r x))
  have he : f.1 x * conj (f.2 y) - g.1 x * conj (g.2 y) =
      (f.1 - g.1) x * conj (f.2 y) + g.1 x * conj ((f.2 - g.2) y) := by
    change _ = (f.1 x - g.1 x) * conj (f.2 y) + g.1 x * conj (f.2 y - g.2 y)
    rw [map_sub]
    ring
  rw [he, pairBound, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hb _ _) (hb _ _))

variable [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure] (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)

include ht in
theorem continuousDensity_elliptic :
    ContinuousDensity ((dg.restrict (ellipticSet F)).prod dg)
      (fun f : S => ellipticDensity f.1 f.2) := by
  have := secondCountable_group (F := F)
  refine ContinuousDensity.of_majorant (π.integrable_elliptic_radial dg dt ht) ?_ ?_
    (π.pairBound 5) (fun f => (π.continuous_pairBound 5 f).continuousAt)
    (π.pairBound_self 5) (fun f g => ae_of_all _ fun z => π.norm_tensor_sub_le 5 f g _ _)
  · intro f
    have h₁ := π.continuous_groupSchwartz f.1
    have h₂ := π.continuous_groupSchwartz f.2
    apply Continuous.aestronglyMeasurable
    unfold ellipticDensity
    fun_prop
  · funext z
    exact zero_mul _

variable (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F))
  (hw : IsWeilQuotient F dg dt dq) {ℓ : ℝ} (hℓ : 0 < ℓ)

include ht hw hℓ in
theorem continuousDensity_splitMass :
    ContinuousDensity (splitMass dt dq ℓ)
      (fun (f : S) (z : D) => orbitalDensity f.1 f.2 z.1 z.2) := by
  have := secondCountable_group (F := F)
  have : OpensMeasurableSpace Q :=
    opensMeasurableSpace_iff_forall_measurableSet.mpr fun _ hs =>
      (hs.preimage QuotientGroup.continuous_mk).measurableSet
  refine ContinuousDensity.of_majorant (π.integrable_split_radial dg dt ht dq hw hℓ) ?_ ?_
    (π.pairBound 4) (fun f => (π.continuous_pairBound 4 f).continuousAt)
    (π.pairBound_self 4) (fun f g => ae_of_all _ fun z => π.norm_tensor_sub_le 4 f g
      (splitConjugacy (z.1,z.2.1)) (splitConjugacy (z.1,z.2.2)))
  · exact fun f => (continuous_orbitalDensity (π.continuous_groupSchwartz f.1)
      (π.continuous_groupSchwartz f.2)).aestronglyMeasurable
  · funext z
    exact zero_mul _

omit [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)] in
theorem norm_split_sub_mul_le (f g : S) (z : D) (a : ℂ) (ha : ‖a‖ ≤ 1 + (v ℓ) z.2) :
    ‖splitDensity f.1 f.2 z * a - splitDensity g.1 g.2 z * a‖ ≤
      π.pairBound 4 f g * ((π.radialDecay 4 (splitConjugacy (z.1,z.2.1)) *
        π.radialDecay 4 (splitConjugacy (z.1,z.2.2))) * (splitWeight ℓ z).toReal) := by
  have hd := normalizedAbs_nonneg (discriminant F z.1)
  have hv : 0 ≤ (v ℓ) z.2 := ENNReal.toReal_nonneg
  have hb : ‖orbitalDensity f.1 f.2 z.1 z.2 - orbitalDensity g.1 g.2 z.1 z.2‖ ≤
      π.pairBound 4 f g * (π.radialDecay 4 (splitConjugacy (z.1,z.2.1)) *
        π.radialDecay 4 (splitConjugacy (z.1,z.2.2))) :=
    π.norm_tensor_sub_le 4 f g _ _
  rw [← sub_mul, splitDensity, splitDensity, ← mul_sub, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hd, splitWeight, haarScale, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hd, ENNReal.toReal_ofReal (add_nonneg zero_le_one hv)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hb hd) ha (norm_nonneg _)
    (mul_nonneg hd ((norm_nonneg _).trans hb))).trans
  exact le_of_eq (by ac_rfl)

include ht hw hℓ in
/-- A measurable multiplier bounded by `1 + v` preserves joint continuity in `L¹`. -/
theorem continuousDensity_split_multiplier (a : D → ℂ) (hm : Measurable a)
    (ha : ∀ z, ‖a z‖ ≤ 1 + (v ℓ) z.2) :
    ContinuousDensity (dt.prod (dq.prod dq))
      (fun (f : S) (z : D) => splitDensity f.1 f.2 z * a z) := by
  have hi := (integrable_withDensity_iff (measurable_splitWeight hℓ)
    (ae_of_all _ fun z => (splitWeight_ne_top ℓ z).lt_top)).mp
    (π.integrable_split_radial dg dt ht dq hw hℓ)
  refine ContinuousDensity.of_majorant hi ?_ ?_ (π.pairBound 4)
    (fun f => (π.continuous_pairBound 4 f).continuousAt) (π.pairBound_self 4)
    (fun f g => ae_of_all _ fun z => π.norm_split_sub_mul_le f g z _ (ha z))
  · exact fun f => ((measurable_splitDensity (π.continuous_groupSchwartz f.1)
      (π.continuous_groupSchwartz f.2)).mul hm).aestronglyMeasurable
  · funext z
    change (_ : ℂ) * (0 * _) * _ = 0
    rw [zero_mul, mul_zero, zero_mul]

include ht hw hℓ in
theorem continuousDensity_split :
    ContinuousDensity (dt.prod (dq.prod dq)) (fun f : S => splitDensity f.1 f.2) := by
  have h := π.continuousDensity_split_multiplier (ζ := ζ) dg dt ht dq hw hℓ
    (fun _ => 1) measurable_const (fun z => by
      rw [norm_one]
      exact le_add_of_nonneg_right ENNReal.toReal_nonneg)
  simpa only [mul_one] using h

include ht hw hℓ in
theorem continuousDensity_volume :
    ContinuousDensity (dt.prod (dq.prod dq))
      (fun (f : S) (z : D) => splitDensity f.1 f.2 z * ((v ℓ) z.2 : ℂ)) := by
  have := secondCountable_group (F := F)
  have : OpensMeasurableSpace Q :=
    opensMeasurableSpace_iff_forall_measurableSet.mpr fun _ hs =>
      (hs.preimage QuotientGroup.continuous_mk).measurableSet
  refine π.continuousDensity_split_multiplier dg dt ht dq hw hℓ _
    (Complex.continuous_ofReal.measurable.comp
      ((continuous_orbitalVolume (F := F) hℓ).measurable.comp measurable_snd)) ?_
  intro z
  have hv : 0 ≤ (v ℓ) z.2 := ENNReal.toReal_nonneg
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv]
  exact le_add_of_nonneg_left zero_le_one

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer
