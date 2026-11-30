import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The power map on a group isomorphic to `ℝ^I` scales Haar measure

On a topological group `G` isomorphic to `Multiplicative (I → ℝ)`, `I` finite, the map
`a ↦ a^l` (`l ≠ 0`) is a homeomorphism carrying every Haar measure `α` to `l^{-|I|} α`.  Hence
`∫ F(a^l) dα(a) = l^{-|I|} ∫ F dα` for every complex function `F`.  See
`PositivePowerMeasure.md`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace Langlands.TraceFormula

set_option linter.unusedSectionVars false

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {I : Type*} [Fintype I]
  [MeasurableSpace (Multiplicative (I → ℝ))] [BorelSpace (Multiplicative (I → ℝ))]
  (E : G ≃ₜ* Multiplicative (I → ℝ)) {l : ℕ} (hl : l ≠ 0)

/-- The additive coordinates `G → I → ℝ`. -/
def logCoord (a : G) : I → ℝ := Multiplicative.toAdd (E a)

theorem logCoord_mul (a b : G) : logCoord E (a * b) = logCoord E a + logCoord E b := by
  simp [logCoord, map_mul, toAdd_mul]

theorem logCoord_pow (a : G) (k : ℕ) : logCoord E (a ^ k) = k • logCoord E a := by
  simp [logCoord, map_pow, toAdd_pow]

theorem continuous_logCoord : Continuous (logCoord E) :=
  continuous_toAdd.comp E.continuous

/-- The inverse of the additive coordinates. -/
def expCoord (v : I → ℝ) : G := E.symm (Multiplicative.ofAdd v)

theorem continuous_expCoord : Continuous (expCoord E) :=
  E.symm.continuous.comp continuous_ofAdd

@[simp] theorem expCoord_logCoord (a : G) : expCoord E (logCoord E a) = a := by
  simp [expCoord, logCoord]

@[simp] theorem logCoord_expCoord (v : I → ℝ) : logCoord E (expCoord E v) = v := by
  simp [expCoord, logCoord]

include hl in
/-- The power map as a homeomorphism. -/
def powHomeomorph : G ≃ₜ G where
  toFun a := a ^ l
  invFun a := expCoord E ((l : ℝ)⁻¹ • logCoord E a)
  left_inv a := by
    apply (expCoord_logCoord E a).symm.trans ?_ |>.symm
    congr 1
    rw [logCoord_pow, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ (by exact_mod_cast hl), one_smul]
  right_inv a := by
    change (expCoord E ((l : ℝ)⁻¹ • logCoord E a)) ^ l = a
    conv_rhs => rw [← expCoord_logCoord E a]
    apply (expCoord_logCoord E _).symm.trans
    congr 1
    rw [logCoord_pow, logCoord_expCoord, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ (by exact_mod_cast hl), one_smul]
  continuous_toFun := continuous_pow l
  continuous_invFun := (continuous_expCoord E).comp
    ((continuous_const_smul ((l : ℝ)⁻¹)).comp (continuous_logCoord E))

theorem measurable_logCoord : Measurable (logCoord E) := (continuous_logCoord E).measurable

theorem measurable_expCoord : Measurable (expCoord E) := (continuous_expCoord E).measurable

variable [LocallyCompactSpace G] [SecondCountableTopology G]

include E hl in
/-- The scaling factor `l^{-|I|}` of the `l`-th power map on Haar measures. -/
theorem map_pow_haar (α : Measure G) [α.IsHaarMeasure] :
    Measure.map (fun a : G => a ^ l) α =
      ENNReal.ofReal (|((l : ℝ) ^ Module.finrank ℝ (I → ℝ))⁻¹|) • α := by
  set β : Measure (I → ℝ) := Measure.map (logCoord E) α with hβ
  have hβinv : IsAddLeftInvariant β := ⟨fun v => by
    rw [hβ, Measure.map_map (measurable_const_add v) (measurable_logCoord E)]
    have hcomp : (fun w => v + w) ∘ logCoord E = logCoord E ∘ (fun a => expCoord E v * a) := by
      funext a
      simp [logCoord_mul]
    rw [hcomp, ← Measure.map_map (measurable_logCoord E) (measurable_const_mul _),
      map_mul_left_eq_self]⟩
  have hβfin : IsFiniteMeasureOnCompacts β := ⟨fun K hK => by
    rw [hβ, Measure.map_apply (measurable_logCoord E) hK.measurableSet]
    have : logCoord E ⁻¹' K = expCoord E '' K := by
      ext a
      constructor
      · intro ha
        exact ⟨logCoord E a, ha, expCoord_logCoord E a⟩
      · rintro ⟨v, hv, rfl⟩
        simpa using hv
    rw [this]
    exact (hK.image (continuous_expCoord E)).measure_lt_top⟩
  have hβsmul := Measure.isAddLeftInvariant_eq_smul β (volume : Measure (I → ℝ))
  have hlR : (l : ℝ) ≠ 0 := by exact_mod_cast hl
  have hvol : Measure.map (fun v : I → ℝ => (l : ℝ) • v) volume =
      ENNReal.ofReal (|((l : ℝ) ^ Module.finrank ℝ (I → ℝ))⁻¹|) • volume := by
    ext t ht
    rw [Measure.map_apply (measurable_const_smul _) ht, Measure.smul_apply, smul_eq_mul,
      Measure.addHaar_preimage_smul volume hlR]
  have hmapβ : Measure.map (logCoord E) (Measure.map (fun a : G => a ^ l) α) =
      ENNReal.ofReal (|((l : ℝ) ^ Module.finrank ℝ (I → ℝ))⁻¹|) • β := by
    rw [Measure.map_map (measurable_logCoord E) (continuous_pow l).measurable]
    have hcomp : logCoord E ∘ (fun a : G => a ^ l) = (fun v => (l : ℝ) • v) ∘ logCoord E := by
      funext a
      simp [logCoord_pow, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [hcomp, ← Measure.map_map (measurable_const_smul _) (measurable_logCoord E), ← hβ,
      hβsmul, Measure.map_smul, hvol, smul_comm]
    exact (measurable_const_smul _).aemeasurable
  have hback : ∀ μ : Measure G, Measure.map (expCoord E) (Measure.map (logCoord E) μ) = μ := by
    intro μ
    rw [Measure.map_map (measurable_expCoord E) (measurable_logCoord E)]
    have : expCoord E ∘ logCoord E = id := funext fun a => expCoord_logCoord E a
    rw [this, Measure.map_id]
  rw [← hback (Measure.map (fun a : G => a ^ l) α), hmapβ, Measure.map_smul, hβ, hback]
  exact (measurable_expCoord E).aemeasurable

include E hl in
/-- `∫ F(a^l) dα(a) = l^{-|I|} ∫ F dα` for every Haar measure `α`. -/
theorem integral_comp_pow_haar (α : Measure G) [α.IsHaarMeasure] (F : G → ℂ) :
    ∫ a, F (a ^ l) ∂α = ((l : ℝ) ^ Fintype.card I)⁻¹ • ∫ a, F a ∂α := by
  have h := integral_map_equiv (powHomeomorph E hl).toMeasurableEquiv F (μ := α)
  have hcoe : ((powHomeomorph E hl).toMeasurableEquiv : G → G) = fun a => a ^ l := rfl
  rw [show Measure.map (powHomeomorph E hl).toMeasurableEquiv α =
      Measure.map (fun a : G => a ^ l) α from by rw [hcoe], map_pow_haar E hl α,
    integral_smul_measure] at h
  change _ = ∫ x, F (x ^ l) ∂α at h
  rw [← h]
  congr 1
  rw [Module.finrank_fintype_fun_eq_card, ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg l) _))]

end Langlands.TraceFormula
