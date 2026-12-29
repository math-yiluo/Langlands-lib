import Langlands.TraceFormula.Ordinary.WeightedCharacter.AxisContinuation
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RegularNormalizationProof
import Langlands.TraceFormula.Ordinary.WeightedCharacter.AxisRatioProof
import Langlands.TraceFormula.Ordinary.WeightedCharacter.LeviWeightsProof
import Langlands.TraceFormula.Ordinary.WeightedCharacter.AnalyticWeightProof
import Langlands.Global.GMFamilyFieldDescentRoots

/-! # Continuation of the weighted sum using regularized quotients -/

noncomputable section
open Filter Langlands.GMFamily Classical
open scoped Topology ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u

private theorem regular_near {r s : ℂ → ℂ} (h : IsOppositePair r s) (t : ℝ) :
    ∀ᶠ u in 𝓝[≠] t, AnalyticAt ℂ r (axis u) ∧ AnalyticAt ℂ s (axis u) ∧
      r (axis u) ≠ 0 ∧ s (axis u) ≠ 0 := by
  have hr := h.1 _ ⟨t, rfl⟩
  have hs := h.2.1 _ ⟨t, rfl⟩
  have hne : ∀ᶠ z in 𝓝[≠] axis t, r z ≠ 0 :=
    hr.eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun hz => (h.2.2 t).1 (meromorphicOrderAt_eq_top_iff.mpr hz))
  have ht := axis_tendsto_punctured t
  filter_upwards [ht.eventually hr.eventually_analyticAt, ht.eventually hs.eventually_analyticAt,
    ht.eventually hne, (h.2.2 t).2] with u hr' hs' hn he
  exact ⟨hr', hs', hn, by simpa [he] using hn⟩

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R A : Finset E} {a : Submodule ℝ E} {r s : E → ℂ → ℂ}
    {T : StrongDual ℝ a → Finset E → StrongDual ℝ a → ℂ}

theorem dense_regularAxis (hA : A ⊆ R) (hn : ∀ α ∈ A, restrictedRoot a α ≠ 0)
    (hp : ∀ α ∈ A, IsOppositePair (r α) (s α)) : Dense (regularAxis a A r s) := by
  obtain ⟨ξ, hξ⟩ := (FieldDescentRoots.dense_genericParams (R := R) (b := a)).nonempty
  intro x
  have ht : Tendsto (fun t : ℝ => x + t • ξ) (𝓝[≠] 0) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ => x + t • ξ) := by fun_prop
    simpa only [zero_smul, add_zero] using
      (hc.continuousWithinAt (s := ({0} : Set ℝ)ᶜ) (x := 0)).tendsto
  refine mem_closure_of_tendsto ht ?_
  change ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ α ∈ A, _
  refine (eventually_all_finset A).mpr fun α hα => ?_
  let v := restrictedRoot a α
  have hne : ξ v ≠ 0 := hξ α (hA hα) (hn α hα)
  have ht' : Tendsto (fun t : ℝ => (x + t • ξ) v) (𝓝[≠] 0) (𝓝[≠] x v) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt.tendsto.comp ht, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin] with t h
    change (x + t • ξ) v ≠ x v
    simpa using mul_ne_zero (show t ≠ 0 from h) hne
  exact ht'.eventually (regular_near (hp α hα) _)

private theorem half_ratio {r s : ℂ → ℂ} (h : IsOppositePair r s) (u : ℝ) :
    let p := fun t => relShift (fun v => axisRatio r s (axis (u + v))) (t / 2)
    AnalyticAt ℝ p 0 ∧ p 0 = 1 := by
  constructor
  · have ha : AnalyticAt ℝ (fun t : ℝ => u + t / 2) 0 :=
      analyticAt_const.add (analyticAt_id.div_const (c := 2))
    exact analyticAt_const.mul (h.ratio_comp ha)
  · simp [relShift, h.ratio_ne_zero]

theorem AnalyticChambers.canonical (hT : AnalyticChambers R a T) (hA : A ⊆ R)
    (hp : ∀ α ∈ A, IsOppositePair (r α) (s α)) :
    AnalyticChambers R a (canonicalFamily a A r s T) := by
  intro x
  constructor
  · unfold canonicalFamily
    dsimp only
    apply (hT x).1.correct_analytic hA
    exact fun α hα => half_ratio (hp α hα) (x (restrictedRoot a α))
  intro S hS
  let l : E → StrongDual ℝ a →L[ℝ] ℝ := fun α => ContinuousLinearMap.apply ℝ ℝ (restrictedRoot a α)
  let B := A.filter (· ∈ S)
  have he : (fun p : StrongDual ℝ a × StrongDual ℝ a => canonicalFamily a A r s T p.1 S p.2) =
      (fun p => shiftProduct B l r s p * T p.1 S p.2) := by
    funext p
    simp only [canonicalFamily, correct, relShift, onRootLine, add_zero, shiftProduct, B,
      Finset.prod_filter, div_eq_mul_inv]
    refine congrArg (· * T p.1 S p.2) (Finset.prod_congr rfl fun α _ => ?_)
    by_cases h : α ∈ S
    · simp only [ite_eq_left h]
      exact mul_comm _ _
    · simp [h]
  rw [he]
  have hs := (axisRatio_analytic.2 (V := StrongDual ℝ a) B l r s
    (fun α hα => hp α (Finset.mem_filter.mp hα).1)).1
  exact (hs (x, 0) (Set.mem_univ _)).mul ((hT x).2 S hS)

private theorem analytic_line {r : ℂ → ℂ} {u : ℝ} (h : AnalyticAt ℂ r (axis u)) :
    AnalyticAt ℝ (fun t : ℝ => r (axis (u + t))) 0 := by
  have ha : AnalyticAt ℝ (fun t : ℝ => u + t) 0 := analyticAt_const.add analyticAt_id
  have hb : AnalyticAt ℝ axis (u + 0) := analyticAt_axis _
  have hc : AnalyticAt ℝ r (axis (u + 0)) := by simpa only [add_zero] using h.restrictScalars
  exact hc.comp (f := fun t : ℝ => axis (u + t)) (hb.comp ha)

private theorem shifted_regular {r s : ℂ → ℂ} (h : IsOppositePair r s) {u : ℝ}
    (hr : AnalyticAt ℂ r (axis u)) (hs : AnalyticAt ℂ s (axis u))
    (hr0 : r (axis u) ≠ 0) (hs0 : s (axis u) ≠ 0) :
    let f := fun t => r (axis (u + t))
    let g := fun t => s (axis (u + t))
    let q := fun t => axisRatio r s (axis (u + t))
    ∀ᶠ t in 𝓝 (0 : ℝ), relShift f t ≠ 0 ∧
      relShift f (t / 2) / relShift g (t / 2) = relShift q (t / 2) := by
  have ht : Tendsto (fun t : ℝ => axis (u + t / 2)) (𝓝 0) (𝓝 (axis u)) := by
    have ha : AnalyticAt ℝ (fun t : ℝ => u + t / 2) 0 :=
      analyticAt_const.add (analyticAt_id.div_const (c := 2))
    simpa only [Function.comp_def, zero_div, add_zero] using ((analyticAt_axis (u + 0 / 2)).continuousAt.tendsto.comp
      ha.continuousAt.tendsto)
  have hn := (analytic_line hr).continuousAt.eventually_ne (by simpa only [add_zero] using hr0)
  filter_upwards [hn, ht.eventually hr.eventually_analyticAt, ht.eventually hs.eventually_analyticAt,
    ht.eventually (hs.continuousAt.eventually_ne hs0)] with t hf ha hb hb0
  constructor
  · exact mul_ne_zero (inv_ne_zero (by simpa only [add_zero] using hr0)) hf
  · simp only [relShift, add_zero, h.ratio_regular u hr hs hs0, h.ratio_regular _ ha hb hb0]
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    ring

private theorem regular_compare {x : StrongDual ℝ a} (hx : x ∈ regularAxis a A r s)
    (hp : ∀ α ∈ A, IsOppositePair (r α) (s α)) (T : StrongDual ℝ a → Finset E → StrongDual ℝ a → ℂ) :
    let f := onRootLine a r x
    let g := onRootLine a s x
    let raw := correct a A (fun α => relShift (f α)) (T x)
    ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ S : Finset E,
      quotientNormalize a A f g raw S Λ = canonicalFamily a A r s T x S Λ := by
  let f := onRootLine a r x
  let g := onRootLine a s x
  let q := onRootLine a (fun α => axisRatio (r α) (s α)) x
  let l (α : E) : StrongDual ℝ a →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (restrictedRoot a α)
  have h : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ α ∈ A, relShift (f α) (l α Λ) ≠ 0 ∧
      relShift (f α) (l α Λ / 2) / relShift (g α) (l α Λ / 2) =
        relShift (q α) (l α Λ / 2) := by
    refine (eventually_all_finset A).mpr fun α hα => ?_
    have hl : Tendsto (l α) (𝓝 0) (𝓝 0) := by simpa only [map_zero] using (l α).continuous.tendsto 0
    obtain ⟨hr, hs, hr0, hs0⟩ := hx α hα
    exact hl.eventually (shifted_regular (hp α hα) hr hs hr0 hs0)
  filter_upwards [h] with Λ hΛ
  intro S
  unfold quotientNormalize rNormalize canonicalFamily correct
  dsimp only
  rw [← mul_assoc, ← Finset.prod_mul_distrib, ← mul_assoc, ← Finset.prod_mul_distrib]
  refine congrArg (· * T x S Λ) (Finset.prod_congr rfl fun α hα => ?_)
  by_cases hm : α ∈ S
  · simp only [ite_eq_left hm]
    have hn : relShift (onRootLine a r x α) (Λ (restrictedRoot a α)) ≠ 0 := (hΛ α hα).1
    rw [mul_assoc, inv_mul_cancel₀ hn, mul_one]
    exact (hΛ α hα).2
  · simp [hm]

private theorem regular_weight (hR : IsRootSet R) (ha : IsLeviSpace R a) (hA : A ⊆ R)
    (hp : ∀ α ∈ A, IsOppositePair (r α) (s α)) (hT : AnalyticChambers R a T)
    {x : StrongDual ℝ a} (hx : x ∈ regularAxis a A r s) {z : ℂ}
    (hz : HasWeight R a (canonicalFamily a A r s T x) z) :
    HasWeight R a (regularMuFamily a A r s T x) z := by
  let f := onRootLine a r x
  let g := onRootLine a s x
  let μ := fun α t => (f α t * g α t)⁻¹
  let raw := correct a A (fun α => relShift (f α)) (T x)
  have hf : ∀ α ∈ A, RegularFactors (f α) (g α) (μ α) := by
    intro α hα
    obtain ⟨hr, hs, hr0, hs0⟩ := hx α hα
    exact ⟨analytic_line hr, analytic_line hs, by simpa only [f, onRootLine, add_zero] using hr0,
      by simpa only [g, onRootLine, add_zero] using hs0, Eventually.of_forall (fun _ => rfl)⟩
  have hraw : IsFamilyGerm R a raw := by
    refine (hT x).1.correct_analytic hA (fun α => relShift (f α)) ?_
    intro α hα
    exact ⟨analyticAt_const.mul (hf α hα).1, inv_mul_cancel₀ (hf α hα).2.2.1⟩
  obtain ⟨w, hw, hwq, _⟩ := (regularNormalization R a hR ha A hA f g μ hf raw hraw).2.2.2.1
  have hw' : HasWeight R a (canonicalFamily a A r s T x) w := by
    apply hwq.congr
    filter_upwards [regular_compare hx hp T] with Λ hΛ
    exact fun S _ => hΛ S
  rw [hz.unique hw' hR ha]
  exact hw

theorem AnalyticChambers.weight_analytic (hT : AnalyticChambers R a T)
    (hR : IsRootSet R) (ha : IsLeviSpace R a) :
    (∀ x, HasWeight R a (T x) (weight R a (T x))) ∧
      AnalyticOnNhd ℝ (fun x => weight R a (T x)) Set.univ := by
  have hw := fun x => (LeviWeights.hasWeight_iff hR ha (hT x).1 _).mpr rfl
  refine ⟨hw, ?_⟩
  obtain ⟨ξ, hξ⟩ := (FieldDescentRoots.dense_genericParams (R := R) (b := a)).nonempty
  have hθ : ∀ S ∈ parabolics R a, theta a S ξ ≠ 0 :=
    fun _ hS => theta_ne_zero_of_offWalls hR ha (Finset.Subset.refl R) hS hξ
  intro x _
  exact (analyticWeight R a hR ha ξ hθ T (fun y => weight R a (T y)) x (hT x).2
    (Eventually.of_forall hw)).2

theorem axisContinuation : AxisContinuationStatement.{u} := by
  intro E _ _ _ R a hR ha A hA hn r s hp T hT
  have hd := dense_regularAxis hA hn hp
  have hc := AnalyticChambers.canonical hT hA hp
  obtain ⟨hw, han⟩ := hc.weight_analytic hR ha
  have hreg : ∀ x ∈ regularAxis a A r s,
      HasWeight R a (regularMuFamily a A r s T x) (canonicalWeight R a A r s T x) :=
    fun x hx => regular_weight hR ha hA hp hT hx (hw x)
  refine ⟨hd, hc, hw, han, hreg, ?_⟩
  intro z hz he
  refine Continuous.ext_on hd hz (continuous_iff_continuousAt.mpr fun x =>
    (han x (Set.mem_univ _)).continuousAt) ?_
  exact fun x hx => (he x hx).unique (hreg x hx) hR ha

end Langlands.TraceFormula.Ordinary.WeightedCharacter
