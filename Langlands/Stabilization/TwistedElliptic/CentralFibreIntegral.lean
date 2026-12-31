import Langlands.Global.OrbitInvariance
import Langlands.Global.OrbitSection

/-! # Testing integration along a group homomorphism on a single set -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Langlands.Stabilization.TwistedElliptic.CentralSequence

open Global.WeilSiegel

variable {K B H : Type*} [Group K] [Group B] [Group H]
  [MeasurableSpace K] [MeasurableMul K] [MeasurableSpace B] [MeasurableMul₂ B]
  [MeasurableInv B] [MeasurableSpace H] [MeasurableMul H]
  [TopologicalSpace B] [T2Space B] [BorelSpace B] [SecondCountableTopology B]
  [SigmaCompactSpace B] [TopologicalSpace H] [T2Space H] [BorelSpace H]
  (j : K →* B) (p : B →* H) (κ : Measure K) (μ : Measure B) (ν : Measure H)
  [SFinite κ] [SFinite μ] [SFinite ν] [κ.IsMulRightInvariant]
  [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [ν.IsMulRightInvariant]

/-- Test the scale on one set by integrating the masses of its fibres,
with zero mass assigned to empty fibres. -/
theorem integral_of_fibre_test (hj : Measurable j) (hp : Continuous p) (hex : j.range = p.ker)
    {s : Set B} (hs : MeasurableSet s) (h0 : μ s ≠ 0) (hf : μ s ≠ ∞)
    (htest : ∀ a : H → ℝ≥0∞, Measurable a → (∀ x, x ∉ range p → a x = 0) →
      (∀ y, a (p y) = κ ((fun k => j k * y) ⁻¹' s)) → (∫⁻ x, a x ∂ν) = μ s)
    (f : B → ℝ≥0∞) (g : H → ℝ≥0∞) (hfm : Measurable f)
    (hoff : ∀ x, x ∉ range p → g x = 0)
    (hon : ∀ y, g (p y) = ∫⁻ k, f (j k * y) ∂κ) :
    (∫⁻ x, g x ∂ν) = ∫⁻ y, f y ∂μ := by
  have hP : MeasurableSet (range p) := by
    rw [show range p = ⋃ n, p '' compactCovering B n by
      rw [← image_iUnion, iUnion_compactCovering, image_univ]]
    exact MeasurableSet.iUnion fun n =>
      ((isCompact_compactCovering B n).image hp).isClosed.measurableSet
  have fib (y z : B) (h : p y = p z) : ∃ k, y = j k * z := by
    have : y * z⁻¹ ∈ j.range := by rw [hex, MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
    obtain ⟨k, hk⟩ := this
    exact ⟨k, by rw [hk, inv_mul_cancel_right]⟩
  obtain ⟨c, hc, hpc⟩ := exists_measurable_orbit_section p hp
  let ξ := ν.restrict (range p)
  have hsec : IsInvariantOrbitSection j ξ p c := by
    refine ⟨hp.measurable, hc, (ae_restrict_mem hP).mono hpc, ?_, fib, ?_⟩
    · intro k y
      have hh : j k ∈ p.ker := by rw [← hex]; exact ⟨k, rfl⟩
      rw [map_mul, MonoidHom.mem_ker.mp hh, one_mul]
    · intro b
      refine ⟨(· * p b), ?_, fun y => map_mul p y b⟩
      have e : (· * p b) ⁻¹' range p = range p := by
        ext x
        change x * p b ∈ p.range ↔ x ∈ p.range
        exact p.range.mul_mem_cancel_right ⟨b, rfl⟩
      simpa only [e] using (measurePreserving_mul_right ν (p b)).restrict_preimage hP
  let u : K × H → B := fun z => j z.1 * c z.2
  have hu : Measurable u := (hj.comp measurable_fst).mul (hc.comp measurable_snd)
  let a := fun x => κ ((fun k => j k * c x) ⁻¹' s)
  have ha : Measurable a := measurable_measure_prodMk_right (μ := κ) (hu hs)
  have test : (κ.prod ξ) (u ⁻¹' s) = μ s := by
    rw [Measure.prod_apply_symm (hu hs)]
    change (∫⁻ x in range p, a x ∂ν) = μ s
    rw [← lintegral_indicator hP]
    refine htest _ (ha.indicator hP) (fun x hx => indicator_of_notMem hx _) ?_
    intro y
    rw [indicator_of_mem (mem_range_self y)]
    obtain ⟨l, hl⟩ := fib (c (p y)) y (hpc _ (mem_range_self y))
    unfold a
    rw [hl, ← measure_preimage_mul_right κ l ((fun k => j k * y) ⁻¹' s)]
    apply congrArg κ
    ext k
    change j k * (j l * y) ∈ s ↔ j (k * l) * y ∈ s
    rw [map_mul, mul_assoc]
  obtain ⟨_, d, hd, hpd, he⟩ := hsec.orbitProduct μ j κ ξ p c hj hs h0 hf test
  have hm : Measurable (fun z : K × H => j z.1 * d z.2) :=
    (hj.comp measurable_fst).mul (hd.comp measurable_snd)
  have eg : (range p).indicator g = g := by
    ext x
    by_cases hx : x ∈ range p
    · exact indicator_of_mem hx _
    · exact (indicator_of_notMem hx _).trans (hoff x hx).symm
  calc
    _ = ∫⁻ x, g x ∂ξ := by rw [show ξ = _ from rfl, ← lintegral_indicator hP, eg]
    _ = ∫⁻ y, f y ∂μ := by
      rw [← he, lintegral_map hfm hm, lintegral_prod_symm
        (fun z : K × H => f (j z.1 * d z.2)) (hfm.comp hm).aemeasurable]
      apply lintegral_congr_ae
      filter_upwards [hpd] with x hx
      have hx' := hx 1
      rw [map_one, one_mul] at hx'
      exact (congrArg g hx').symm.trans (hon (d x))

end Langlands.Stabilization.TwistedElliptic.CentralSequence
