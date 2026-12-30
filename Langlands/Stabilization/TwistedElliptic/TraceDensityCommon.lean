import Langlands.Stabilization.TwistedElliptic.TraceDensityCalibration
import Langlands.Stabilization.TwistedElliptic.SpecialTransport

/-! # Local ratios from common parameters and a tangent comparison -/

noncomputable section

open MeasureTheory Topology Filter

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

universe u v w

variable {B C : Type v} [Group B] [TopologicalSpace B] [Group C] [TopologicalSpace C]
  {K : Type u} [NontriviallyNormedField K] {R : Type w} [CommRing R] [Algebra K R]
  {S : Subgroup B} {T : Subgroup C} {d n : ℕ}
  {M : B → Matrix (Fin n) (Fin n) K} {N : C → Matrix (Fin n) (Fin n) K}
  {f : (Fin d → K) → S} {g : (Fin d → K) → T} {Q : Matrix (Fin d) (Fin d) R}

/-- Realization of a comparison in two multiplicative matrix maps.
The parameters and the matrix relating their tangent bases can be
specified independently of the matrix maps. -/
def HasCommonCharts (f : (Fin d → K) → S) (g : (Fin d → K) → T)
    (Q : Matrix (Fin d) (Fin d) R)
    (M : B → Matrix (Fin n) (Fin n) K) (N : C → Matrix (Fin n) (Fin n) K) : Prop :=
  M 1 = 1 ∧ (∀ x y, M (x * y) = M x * M y) ∧
  N 1 = 1 ∧ (∀ x y, N (x * y) = N x * N y) ∧
  ∃ (c : Chart S M d) (a : Chart T N d), c.param = f ∧ a.param = g ∧
    c.gram.det ≠ 0 ∧ a.gram.det ≠ 0 ∧ RelatedBy Q c.tangent a.tangent

theorem HasCommonCharts.ratio (h : HasCommonCharts f g Q M N) (p : ℕ) :
    ∃ U V b, LocalRatio S T M N p U V b := by
  obtain ⟨_, _, _, _, c, a, _, _, hc, ha, _⟩ := h
  exact ⟨_, _, _, d, c, a, hc, ha, rfl, rfl, rfl⟩

variable [IsTopologicalGroup B] [IsTopologicalGroup C]
  [MeasurableSpace S] [MeasurableSpace T] [BorelSpace S] [BorelSpace T]
  [SecondCountableTopology S] [SecondCountableTopology T]
  [LocallyCompactSpace S] [LocallyCompactSpace T]

/-- Choose the two measures once. The resulting ratio holds for all matrix
pairs admitting the same parameters and tangent comparison, with arbitrary
nondegenerate charts in those matrix pairs. -/
theorem HasCommonCharts.measures [Nontrivial R] {p : ℕ} (h : HasCommonCharts f g Q M N)
    (hf : ChartField K p) :
    ∃ (m : Measure S) (l : Measure T), m.IsHaarMeasure ∧ l.IsHaarMeasure ∧
      ∀ {k : ℕ} {M' : B → Matrix (Fin k) (Fin k) K} {N' : C → Matrix (Fin k) (Fin k) K},
        HasCommonCharts f g Q M' N' → ∀ U V b, LocalRatio S T M' N' p U V b →
          Tendsto (fun r => (m (Subtype.val ⁻¹' U r)).toReal /
            (l (Subtype.val ⁻¹' V r)).toReal) (𝓝[>] (0 : ℝ)) (𝓝 b) := by
  have : ProperSpace K := hf.1
  obtain ⟨hM, hm, hN, hn, c, a, rfl, rfl, hc, ha, hr⟩ := h
  obtain ⟨m, hm', hcal⟩ := Chart.exists_calibrated hf Measure.haar Measure.haar
    (c.hasStrictProduct hc hM hm) (a.hasStrictProduct ha hN hn) hc ha
  refine ⟨m, Measure.haar, hm', inferInstance, ?_⟩
  intro k M' N' h' U V b ht
  obtain ⟨hM', hm₁, hN', hn₁, c', a', he, he', hc', ha', hr'⟩ := h'
  have hcal' := hcal.of_params he he' hr' hr ha' ha
  obtain ⟨e, b, t, hb, ht, rfl, rfl, rfl⟩ := ht
  simp_rw [Chart.tube_one_preimage]
  exact hcal'.change hf hM' hm₁ hN' hn₁ hb ht hc' ha'

end Langlands.Stabilization.TwistedElliptic.TraceDensity
