import Langlands.TraceFormula.Ordinary.RelativeTwists
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Spectral measure from the inducing families of a fixed radius -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1000000

open MeasureTheory
open scoped Classical ENNReal

namespace Langlands.TraceFormula.Ordinary

universe u

variable {F : Type} [Field F] {S : LeviSystem F}

namespace LeviSystem

variable (S)

def measureWeight (N M : S.Levi) : ℝ≥0∞ :=
  ENNReal.ofReal ((S.weylOrder M : ℝ) / S.weylOrder N)

theorem measureWeight_ne_zero (N M : S.Levi) : S.measureWeight N M ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (div_pos (Nat.cast_pos.mpr (S.weylOrder_pos M))
    (Nat.cast_pos.mpr (S.weylOrder_pos N)))).ne'

theorem measureWeight_ne_top (N M : S.Levi) : S.measureWeight N M ≠ ∞ :=
  ENNReal.ofReal_ne_top

@[simp] theorem measureWeight_self (M : S.Levi) : S.measureWeight M M = 1 := by
  have h : (S.weylOrder M : ℝ) ≠ 0 := (Nat.cast_pos.mpr (S.weylOrder_pos M)).ne'
  simp [measureWeight, div_self h]

theorem measureWeight_smul (N M : S.Levi) (x : ℂ) :
    (S.measureWeight N M).toReal • x = S.weight N M * x := by
  rw [measureWeight, ENNReal.toReal_ofReal (by positivity), Complex.real_smul, weight]
  push_cast
  rfl

end LeviSystem

namespace LeviInputs.Level

variable [NumberField F] {B : LeviInputs S} (L : B.Level) [∀ M, MeasurableSpace (L.Rep.{u} M)]

/-- Discrete classes and constituent families for the relative inductions
at one radius. `branch` chooses the irreducible class almost everywhere. -/
structure InducingFamilies where
  disc : ∀ M, Set (L.Rep.{u} M)
  countable : ∀ M, (disc M).Countable
  axis : ∀ {M N : S.Levi} (h : M ≤ N), Measure (L.RelativeTwists h)
  haar : ∀ {M N : S.Levi} (h : M ≤ N), (axis h).IsHaarMeasure
  normalized : ∀ M, axis (le_refl M) Set.univ = 1
  constituents : ∀ {M N : S.Levi} (h : M ≤ N), ↥(disc M) → L.RelativeTwists h →
    Multiset (L.Rep.{u} N)
  branch : ∀ {M N : S.Levi} (h : M ≤ N), ↥(disc M) → L.RelativeTwists h → L.Rep.{u} N
  measurable : ∀ {M N : S.Levi} (h : M ≤ N) ρ, AEMeasurable (branch h ρ) (axis h)
  regular : ∀ {M N : S.Levi} (h : M ≤ N) ρ,
    ∀ᵐ ξ ∂axis h, constituents h ρ ξ = {branch h ρ ξ}
  diagonal : ∀ M ρ ξ, constituents (le_refl M) ρ ξ = {ρ.val}

namespace InducingFamilies

variable {L} (P : L.InducingFamilies.{u}) {M N : S.Levi}

instance discCountable (M : S.Levi) : Countable ↥(P.disc M) := (P.countable M).to_subtype

/-- Include constituents at exceptional parameters as well. -/
def spectrum (N : S.Levi) : Set (L.Rep N) :=
  {π | ∃ (M : S.Levi) (h : M ≤ N) (ρ : P.disc M) (ξ : L.RelativeTwists h),
    π ∈ P.constituents h ρ ξ}

theorem disc_subset (N : S.Levi) : P.disc N ⊆ P.spectrum N := by
  intro π hπ
  exact ⟨N, le_rfl, ⟨π, hπ⟩, 1, by simp [P.diagonal]⟩

/-- Sum the Haar pushforwards over the discrete classes of `M`. -/
def induced (h : M ≤ N) : Measure (L.Rep N) :=
  Measure.sum fun ρ : P.disc M => (P.axis h).map (P.branch h ρ)

/-- Changing the origin on each orbit and the choice on its null exceptional
set leaves its contribution to the measure unchanged. -/
theorem induced_eq_of_translate (h : M ≤ N) (x : P.disc M → L.RelativeTwists h)
    (b : P.disc M → L.RelativeTwists h → L.Rep N)
    (hb : ∀ ρ, ∀ᵐ ξ ∂P.axis h, P.constituents h ρ (x ρ * ξ) = {b ρ ξ}) :
    P.induced h = Measure.sum (fun ρ : P.disc M => (P.axis h).map (b ρ)) := by
  have := P.haar h
  unfold induced
  congr 1
  funext ρ
  have hm := measurePreserving_mul_left (P.axis h) (x ρ)
  have hr : ∀ᵐ ξ ∂P.axis h, P.constituents h ρ (x ρ * ξ) = {P.branch h ρ (x ρ * ξ)} := by
    apply ae_of_ae_map hm.measurable.aemeasurable (p := fun y =>
      P.constituents h ρ y = {P.branch h ρ y})
    rw [hm.map_eq]
    exact P.regular h ρ
  have hg : AEMeasurable (P.branch h ρ) ((P.axis h).map (x ρ * ·)) := by
    rw [hm.map_eq]
    exact P.measurable h ρ
  have he := AEMeasurable.map_map_of_aemeasurable hg hm.measurable.aemeasurable
  rw [hm.map_eq] at he
  rw [he]
  apply Measure.map_congr
  filter_upwards [hr, hb ρ] with ξ h₁ h₂
  exact Multiset.singleton_inj.mp (h₁.symm.trans h₂)

theorem induced_self (M : S.Levi) : P.induced (le_refl M) =
    Measure.sum (fun ρ : P.disc M => Measure.dirac ρ.val) := by
  unfold induced
  congr 1
  funext ρ
  have he : P.branch (le_refl M) ρ =ᵐ[P.axis (le_refl M)] fun _ => ρ.val := by
    filter_upwards [P.regular (le_refl M) ρ] with ξ hξ
    simpa only [P.diagonal, Multiset.singleton_inj] using hξ.symm
  rw [Measure.map_congr he, Measure.map_const, P.normalized, one_smul]

/-- The summand for `M` in the measure formula for `N`. -/
def part (N M : S.Levi) : Measure (L.Rep N) :=
  if h : M ≤ N then S.measureWeight N M • P.induced h else 0

/-- Formula (3.11) as a measure on the full unitary classes. -/
def spectralMeasure (N : S.Levi) : Measure (L.Rep N) := ∑ M : S.Levi, P.part N M

theorem spectralMeasure_split (N : S.Levi) : P.spectralMeasure N =
    Measure.sum (fun ρ : P.disc N => Measure.dirac ρ.val) +
      ∑ M ∈ Finset.univ.erase N, P.part N M := by
  rw [spectralMeasure, ← Finset.add_sum_erase _ _ (Finset.mem_univ N)]
  congr 1
  rw [part, dite_eq_left le_rfl, LeviSystem.measureWeight_self, one_smul, P.induced_self]

theorem ae_spectrum (N : S.Levi) (hs : MeasurableSet (P.spectrum N)) :
    ∀ᵐ π ∂P.spectralMeasure N, π ∈ P.spectrum N := by
  rw [spectralMeasure, ← Measure.sum_fintype, Measure.ae_sum_iff]
  intro M
  unfold part
  split
  next h =>
    apply Measure.ae_smul_measure
    rw [induced, Measure.ae_sum_iff]
    intro ρ
    apply (ae_map_iff (P.measurable h ρ) hs).mpr
    filter_upwards [P.regular h ρ] with ξ he
    exact ⟨M, h, ρ, ξ, by rw [he]; simp⟩
  next => simp

variable {E : Type*} [NormedAddCommGroup E]

/-- Evaluation of an integrand with the multiplicity convention for induction. -/
def inducedValue (h : M ≤ N) (f : L.Rep N → E) (ρ : P.disc M) (ξ : L.RelativeTwists h) : E :=
  ((P.constituents h ρ ξ).map f).sum

theorem inducedValue_ae (h : M ≤ N) (f : L.Rep N → E) (ρ : P.disc M) :
    P.inducedValue h f ρ =ᵐ[P.axis h] f ∘ P.branch h ρ := by
  filter_upwards [P.regular h ρ] with ξ he
  simp [inducedValue, he]

theorem integral_induced [NormedSpace ℝ E] (h : M ≤ N) {f : L.Rep N → E} (hf : Integrable f (P.induced h)) :
    ∫ π, f π ∂P.induced h = ∑' ρ : P.disc M, ∫ ξ, P.inducedValue h f ρ ξ ∂P.axis h := by
  unfold induced at hf ⊢
  rw [integral_sum_measure hf]
  refine tsum_congr fun ρ => ?_
  rw [integral_map (P.measurable h ρ) (hf.mono_measure (Measure.le_sum _ ρ)).aestronglyMeasurable]
  exact integral_congr_ae (P.inducedValue_ae h f ρ).symm

theorem integrable_induced_iff (h : M ≤ N) {f : L.Rep N → E} (hf : StronglyMeasurable f) :
    Integrable f (P.induced h) ↔
      (∀ ρ : P.disc M, Integrable (P.inducedValue h f ρ) (P.axis h)) ∧
      Summable (fun ρ : P.disc M => ∫ ξ, ‖P.inducedValue h f ρ ξ‖ ∂P.axis h) := by
  rw [induced, integrable_sum_measure_iff]
  refine and_congr (forall_congr' fun ρ => ?_) ?_
  · rw [integrable_map_measure hf.aestronglyMeasurable (P.measurable h ρ)]
    exact integrable_congr (P.inducedValue_ae h f ρ).symm
  · have he (ρ : P.disc M) :
        (∫ π, ‖f π‖ ∂(P.axis h).map (P.branch h ρ)) =
          ∫ ξ, ‖P.inducedValue h f ρ ξ‖ ∂P.axis h := by
      rw [integral_map (P.measurable h ρ) hf.norm.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [P.inducedValue_ae h f ρ] with ξ heq
      exact congrArg norm heq.symm
    simp_rw [he]

theorem integrable_iff {f : L.Rep N → E} : Integrable f (P.spectralMeasure N) ↔
    ∀ (M : S.Levi) (h : M ≤ N), Integrable f (P.induced h) := by
  rw [spectralMeasure, integrable_finsetSum_measure]
  constructor
  · intro hf M h
    have hm := hf M (Finset.mem_univ _)
    rwa [part, dite_eq_left h, integrable_smul_measure (S.measureWeight_ne_zero _ _)
      (S.measureWeight_ne_top _ _)] at hm
  · intro hf M _
    unfold part
    split
    next h => exact (hf M h).smul_measure (S.measureWeight_ne_top _ _)
    next => simp

theorem integral_spectralMeasure {f : L.Rep N → ℂ} (hf : Integrable f (P.spectralMeasure N)) :
    ∫ π, f π ∂P.spectralMeasure N = ∑ M : S.Levi, if h : M ≤ N then
      S.weight N M * ∑' ρ : P.disc M, ∫ ξ, P.inducedValue h f ρ ξ ∂P.axis h else 0 := by
  have hi := P.integrable_iff.mp hf
  unfold spectralMeasure at hf ⊢
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp hf)]
  refine Finset.sum_congr rfl fun M _ => ?_
  by_cases h : M ≤ N
  · rw [part, dite_eq_left h, dite_eq_left h, integral_smul_measure, LeviSystem.measureWeight_smul,
      P.integral_induced h (hi M h)]
  · simp [part, h]

end InducingFamilies
end LeviInputs.Level
end Langlands.TraceFormula.Ordinary
