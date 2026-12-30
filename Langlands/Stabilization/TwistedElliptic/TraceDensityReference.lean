import Langlands.Stabilization.TwistedElliptic.TraceDensityCommon

/-! # Local trace densities relative to a fixed measure -/

noncomputable section

open MeasureTheory Topology Filter Metric
open scoped NNReal

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {B : Type v} [Group B] [TopologicalSpace B]
  {K : Type u} [NontriviallyNormedField K] {n d p : ℕ}
  {S T D : Subgroup B} [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace D]
  {m : Measure S} {l : Measure T} {μ : Measure D} {M : B → Matrix (Fin n) (Fin n) K}

/-- A chart comparison exists and agrees with every other nondegenerate comparison
in the same representation. The reference group carries the fixed measure `μ`. -/
def Against (M : B → Matrix (Fin n) (Fin n) K) (p : ℕ) (m : Measure S) (μ : Measure D) : Prop :=
  (∃ (d : ℕ) (c : Chart S M d) (a : Chart D M d), c.gram.det ≠ 0 ∧ a.gram.det ≠ 0) ∧
  ∀ {d : ℕ} (c : Chart S M d) (a : Chart D M d), c.gram.det ≠ 0 → a.gram.det ≠ 0 →
    c.Calibrated a p m μ

/-- A common reference measure cancels. Strict coordinate transitions on the
reference group identify the dimensions chosen for the two comparisons. -/
theorem Against.compare [CompleteSpace K] (h : Against M p m μ) (k : Against M p l μ) :
    Against M p m l := by
  obtain ⟨j, c, a, hc, ha⟩ := h.1
  obtain ⟨i, b, a', hb, ha'⟩ := k.1
  obtain ⟨L, _⟩ := Chart.exists_transition_same ha ha'
  obtain rfl := Chart.dimension_eq L
  refine ⟨⟨j, c, b, hc, hb⟩, ?_⟩
  intro d u v hu hv
  obtain ⟨J, _⟩ := Chart.exists_transition_same hc hu
  obtain rfl := Chart.dimension_eq J
  have hv' := k.2 v a hv ha
  have hp := div_pos (v.density_pos p hv) (a.density_pos p ha)
  unfold Chart.Calibrated at hv' ⊢
  have hlim := h.2 u a hu ha
  unfold Chart.Calibrated at hlim
  have hdiv := hlim.div hv' hp.ne'
  rw [div_div_div_cancel_right₀ (a.density_pos p ha).ne'] at hdiv
  apply hdiv.congr'
  filter_upwards [hv'.eventually_ne hp.ne'] with r hr
  have hμ : (μ (a.param '' ball 0 r)).toReal ≠ 0 := by
    intro he
    apply hr
    rw [he, div_zero]
  exact div_div_div_cancel_right₀ hμ _ _

theorem Against.ratio (h : Against M p m l) : ∃ U V a, LocalRatio S T M M p U V a := by
  obtain ⟨i, c, b, hc, hb⟩ := h.1
  exact ⟨_, _, _, i, c, b, hc, hb, rfl, rfl, rfl⟩

theorem Against.limit (h : Against M p m l) {U V a} (ht : LocalRatio S T M M p U V a) :
    Tendsto (fun r => (m (Subtype.val ⁻¹' U r)).toReal / (l (Subtype.val ⁻¹' V r)).toReal)
      (𝓝[>] (0 : ℝ)) (𝓝 a) := by
  obtain ⟨j, c, b, hc, hb, rfl, rfl, rfl⟩ := ht
  simp_rw [Chart.tube_one_preimage]
  exact h.2 c b hc hb

variable [IsTopologicalGroup B] [BorelSpace S] [BorelSpace D]
  [SecondCountableTopology S] [SecondCountableTopology D]
  [LocallyCompactSpace S] [LocallyCompactSpace D]
  {R : Type w} [CommRing R] [Algebra K R] [Nontrivial R]
  {f : (Fin d → K) → S} {g : (Fin d → K) → D} {Q : Matrix (Fin d) (Fin d) R}

/-- With the measure on the reference subgroup prescribed, one source measure
works for every representation admitting these common parameters and comparison. -/
theorem HasCommonCharts.against (h : HasCommonCharts f g Q M M)
    (hf : ChartField K p) (μ : Measure D) [μ.IsHaarMeasure] :
    ∃ m : Measure S, m.IsHaarMeasure ∧
      ∀ {j : ℕ} {N : B → Matrix (Fin j) (Fin j) K},
        HasCommonCharts f g Q N N → Against N p m μ := by
  have : ProperSpace K := hf.1
  obtain ⟨hM, hm, _, _, c, a, rfl, rfl, hc, ha, hr⟩ := h
  obtain ⟨m, hm', hcal⟩ := Chart.exists_calibrated hf Measure.haar μ
    (c.hasStrictProduct hc hM hm) (a.hasStrictProduct ha hM hm) hc ha
  refine ⟨m, hm', ?_⟩
  intro j N hn
  obtain ⟨hN, hmul, _, _, c', a', he, he', hc', ha', hr'⟩ := hn
  have hcal' := hcal.of_params he he' hr' hr ha' ha
  refine ⟨⟨_, c', a', hc', ha'⟩, ?_⟩
  intro i b t hb ht
  exact hcal'.change hf hN hmul hN hmul hb ht hc' ha'

end Langlands.Stabilization.TwistedElliptic.TraceDensity
