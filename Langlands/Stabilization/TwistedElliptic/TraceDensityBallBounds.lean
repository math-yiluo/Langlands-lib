import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod

/-! # Volume bounds by averaging translates in local coordinates -/

noncomputable section

open MeasureTheory Topology Filter Metric
open scoped ENNReal

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

variable {E G : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G]
  (f : E → G) (ν : Measure E) (m : Measure G)
  [ν.IsAddHaarMeasure] [m.IsMulLeftInvariant] [SFinite ν] [SFinite m]

/-- Translates of a target set by chart points in a coordinate set. -/
def translates (U : Set E) (W : Set G) : Set (E × G) :=
  {z | z.1 ∈ U ∧ (f z.1)⁻¹ * z.2 ∈ W}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] in
theorem translates_open {U : Set E} {W : Set G}
    (hU : IsOpen U) (hW : IsOpen W) (hf : ContinuousOn f U) :
    IsOpen (translates f U W) := by
  have hc : ContinuousOn (fun z : E × G => (f z.1)⁻¹ * z.2) (Prod.fst ⁻¹' U) :=
    (hf.comp continuous_fst.continuousOn (fun _ h => h)).inv.mul continuous_snd.continuousOn
  exact hc.isOpen_inter_preimage (hU.preimage continuous_fst) hW

omit [ν.IsAddHaarMeasure] [SFinite ν] in
theorem translates_mass {U : Set E} {W : Set G}
    (hU : IsOpen U) (hW : IsOpen W) (hf : ContinuousOn f U) :
    (ν.prod m) (translates f U W) = m W * ν U := by
  rw [Measure.prod_apply (translates_open f hU hW hf).measurableSet,
    ← lintegral_indicator_const hU.measurableSet]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ U
  · have he : Prod.mk x ⁻¹' translates f U W = (fun g => (f x)⁻¹ * g) ⁻¹' W := by
      ext
      simp [translates, hx]
    rw [he, measure_preimage_mul, Set.indicator_of_mem hx]
  · have he : Prod.mk x ⁻¹' translates f U W = ∅ := by
      ext
      simp [translates, hx]
    rw [he, measure_empty, Set.indicator_of_notMem hx]

/-- A lower bound using a coordinate ball contained in each section over
the fixed chart image. -/
theorem ball_lower {V D : Set E} {W : Set G} {l : ℝ}
    (hV : IsOpen V) (hW : IsOpen W) (hf : ContinuousOn f V) (hD : IsOpen (f '' D))
    (hl : ∀ y ∈ D, ∀ x ∈ ball y l, x ∈ V ∧ (f x)⁻¹ * f y ∈ W) :
    ν (ball (0 : E) l) * m (f '' D) ≤ m W * ν V := by
  rw [← translates_mass f ν m hV hW hf,
    Measure.prod_apply_symm (translates_open f hV hW hf).measurableSet,
    ← lintegral_indicator_const hD.measurableSet]
  apply lintegral_mono
  intro g
  by_cases hg : g ∈ f '' D
  · rw [Set.indicator_of_mem hg]
    obtain ⟨y, hy, rfl⟩ := hg
    rw [← Measure.addHaar_ball_center ν y l]
    exact measure_mono (fun x hx => hl y hy x hx)
  · rw [Set.indicator_of_notMem hg]
    exact zero_le

/-- An upper bound using the support of the translates and a coordinate
ball containing each section over that support. -/
theorem ball_upper {U D : Set E} {W : Set G} {h : ℝ}
    (hU : IsOpen U) (hW : IsOpen W) (hf : ContinuousOn f U) (hD : IsOpen (f '' D))
    (hinj : D.InjOn f)
    (hu : ∀ x ∈ U, ∀ z ∈ W, ∃ y ∈ D, f y = f x * z ∧ x ∈ ball y h) :
    m W * ν U ≤ ν (ball (0 : E) h) * m (f '' D) := by
  rw [← translates_mass f ν m hU hW hf,
    Measure.prod_apply_symm (translates_open f hU hW hf).measurableSet,
    ← lintegral_indicator_const hD.measurableSet]
  apply lintegral_mono
  intro g
  have hs (x) (hx : (x, g) ∈ translates f U W) :
      ∃ y ∈ D, f y = g ∧ x ∈ ball y h := by
    simpa only [mul_inv_cancel_left] using hu x hx.1 _ hx.2
  by_cases hg : g ∈ f '' D
  · rw [Set.indicator_of_mem hg]
    obtain ⟨y, hy, rfl⟩ := hg
    rw [← Measure.addHaar_ball_center ν y h]
    apply measure_mono
    intro x hx
    obtain ⟨z, hz, he, hb⟩ := hs x hx
    rwa [← hinj hz hy he]
  · rw [Set.indicator_of_notMem hg]
    have he : (fun x => (x, g)) ⁻¹' translates f U W = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨y, hy, he, _⟩ := hs x hx
      exact hg ⟨y, hy, he⟩
    dsimp only
    rw [he, measure_empty]

end Langlands.Stabilization.TwistedElliptic.TraceDensity
