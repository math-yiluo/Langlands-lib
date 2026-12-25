import Langlands.TraceFormula.Ordinary.WeightedCharacter.AxisRatio

/-! # Removing singularities of the opposite-root quotient -/

noncomputable section

open Filter
open scoped Topology ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v

theorem analyticAt_axis (t : ℝ) : AnalyticAt ℝ axis t :=
  (Complex.ofRealCLM.analyticAt t).mul analyticAt_const

theorem axis_tendsto_punctured (t : ℝ) : Tendsto axis (𝓝[≠] t) (𝓝[≠] axis t) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨(analyticAt_axis t).continuousAt.continuousWithinAt.tendsto, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin] with u hu
  intro he
  exact hu (Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero he))

namespace IsOppositePair

variable {r s : ℂ → ℂ} (h : IsOppositePair r s)

include h

theorem ratio_eq (t : ℝ) :
    axisRatio r s =ᶠ[𝓝[≠] axis t] (r / s) :=
  (h.1.div h.2.1).toMeromorphicNFOn_eq_self_on_nhdsNE ⟨t, rfl⟩

theorem ratio_regular (t : ℝ) (hr : AnalyticAt ℂ r (axis t)) (hs : AnalyticAt ℂ s (axis t))
    (hs0 : s (axis t) ≠ 0) :
    axisRatio r s (axis t) = r (axis t) / s (axis t) := by
  have ha : AnalyticAt ℂ (r / s) (axis t) := hr.div hs hs0
  unfold axisRatio
  rw [toMeromorphicNFOn_eq_toMeromorphicNFAt (h.1.div h.2.1) ⟨t, rfl⟩,
    toMeromorphicNFAt_eq_self.mpr ha.meromorphicNFAt]
  rfl

private theorem ratio_norm_limit (t : ℝ) :
    Tendsto (fun u => ‖axisRatio r s (axis u)‖) (𝓝[≠] t) (𝓝 1) := by
  have hr : ∀ᶠ z in 𝓝[≠] axis t, r z ≠ 0 :=
    (h.1 _ ⟨t, rfl⟩).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun hz => (h.2.2 t).1 (meromorphicOrderAt_eq_top_iff.mpr hz))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(axis_tendsto_punctured t).eventually hr, (h.2.2 t).2,
    (axis_tendsto_punctured t).eventually (h.ratio_eq t)] with u hu hs he
  simp [he, hs, div_self (norm_ne_zero_iff.mpr hu)]

theorem ratio_analytic (t : ℝ) : AnalyticAt ℂ (axisRatio r s) (axis t) := by
  have hnf : MeromorphicNFAt (axisRatio r s) (axis t) :=
    meromorphicNFOn_toMeromorphicNFOn (r / s) (Set.range axis) ⟨t, rfl⟩
  apply hnf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
  by_contra! hp
  have htop := tendsto_norm_atTop_iff_cobounded.mpr
    (tendsto_cobounded_of_meromorphicOrderAt_neg hp)
  exact not_tendsto_atTop_of_tendsto_nhds (h.ratio_norm_limit t)
    (htop.comp (axis_tendsto_punctured t))

theorem ratio_norm (t : ℝ) : ‖axisRatio r s (axis t)‖ = 1 := by
  have ht := (h.ratio_analytic t).continuousAt.continuousWithinAt.tendsto
    (s := ({axis t}ᶜ : Set ℂ))
  exact tendsto_nhds_unique (ht.comp (axis_tendsto_punctured t)).norm (h.ratio_norm_limit t)

theorem ratio_ne_zero (t : ℝ) : axisRatio r s (axis t) ≠ 0 :=
  norm_ne_zero_iff.mp ((h.ratio_norm t).symm ▸ one_ne_zero)

theorem ratio_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → ℝ} {x : V} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y => axisRatio r s (axis (f y))) x := by
  have ha : AnalyticAt ℝ (axisRatio r s) (axis (f x)) := (h.ratio_analytic _).restrictScalars
  exact ha.comp (f := axis ∘ f) ((analyticAt_axis (f x)).comp hf)

end IsOppositePair

theorem axisRatio_analytic : AxisRatioStatement.{u,v} := by
  constructor
  · intro r s h t
    exact ⟨h.ratio_analytic t, h.ratio_norm t, h.ratio_eq t, h.ratio_regular t⟩
  intro ι V _ _ A l r s h
  refine ⟨?_, ?_, ?_⟩
  · intro p _
    unfold shiftProduct
    apply Finset.analyticAt_fun_prod
    intro α hα
    have hx := ((l α).comp (ContinuousLinearMap.fst ℝ V V)).analyticAt p
    have hy := ((l α).comp (ContinuousLinearMap.snd ℝ V V)).analyticAt p
    refine AnalyticAt.div ((h α hα).ratio_comp ?_) ((h α hα).ratio_comp ?_)
      ((h α hα).ratio_ne_zero _)
    · exact hx.add (hy.div_const (c := 2))
    · exact hx
  · intro p
    rw [shiftProduct, norm_prod]
    apply Finset.prod_eq_one
    intro α hα
    rw [norm_div, (h α hα).ratio_norm, (h α hα).ratio_norm, div_one]
  · intro x
    apply Finset.prod_eq_one
    intro α hα
    simp only [map_zero, zero_div, add_zero]
    exact div_self ((h α hα).ratio_ne_zero _)

end Langlands.TraceFormula.Ordinary.WeightedCharacter
