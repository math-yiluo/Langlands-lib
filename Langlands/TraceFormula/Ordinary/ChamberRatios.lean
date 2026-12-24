import Langlands.TraceFormula.Ordinary.OutsideCoefficient
import Langlands.TraceFormula.Ordinary.OutsideChange
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Smooth chamber representatives for partial L-ratios -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Langlands.GMFamily Filter Classical
open scoped RealInnerProductSpace Topology ContDiff ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.ChamberSplitting

open OutsideSplitting OutsideEstimate OutsideRatios

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R P : Finset E} {a L : Submodule ℝ E} {c : Family a} {p : Submodule ℝ E → ℂ}

/-- A single smooth representative valid for all face sums near the origin. -/
structure Representative (R : Finset E) (a : Submodule ℝ E) (c : Family a)
    (p : Submodule ℝ E → ℂ) where
  scalar : Family a
  family : IsFamily R a scalar
  limits : HasLimits R a scalar p
  same : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ Q, c Q Λ = scalar Q Λ

theorem inner_approach (R : Finset E) (a : Submodule ℝ E) :
    Tendsto (innerSL ℝ : a → StrongDual ℝ a) (approach R a) (𝓝 0) := by
  simpa only [map_zero] using ((innerSL ℝ (E := a)).continuous.tendsto 0).mono_left
    (show approach R a ≤ 𝓝 0 from nhdsWithin_le_nhds)

theorem Representative.mul_limit (H : Representative R a c p) {d : Family a} {z : ℂ}
    (hz : Tendsto (fun x : a => cM R a (familyMul a c d) (innerSL ℝ x))
      (approach R a) (𝓝 z)) :
    Tendsto (fun x : a => cM R a (familyMul a H.scalar d) (innerSL ℝ x))
      (approach R a) (𝓝 z) := by
  apply hz.congr'
  filter_upwards [(inner_approach R a).eventually H.same] with x hx
  simp only [cM, familyMul, hx]

theorem representative_of_analytic (hf : ∀ Q ∈ parabolics R a,
    AnalyticAt ℝ (c Q) 0)
    (hw : ∀ Q ∈ parabolics R a, ∀ Q' ∈ parabolics R a, ∀ v : a,
      IsAdjacentAlong R a Q Q' v → ∀ Λ : StrongDual ℝ a, Λ v = 0 → c Q Λ = c Q' Λ)
    (hc : HasLimits R a c p) : Nonempty (Representative R a c p) := by
  have hn : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a),
      ∀ Q ∈ parabolics R a, AnalyticAt ℝ (c Q) Λ :=
    (eventually_all_finset _).mpr fun Q hQ => (hf Q hQ).eventually_analyticAt
  obtain ⟨r, hr, h⟩ :=
    (Metric.nhds_basis_closedBall (x := (0 : StrongDual ℝ a))).eventually_iff.mp hn
  let b : ContDiffBump (0 : StrongDual ℝ a) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let d : Family a := fun Q Λ => b Λ • c Q Λ
  have he : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ Q, c Q Λ = d Q Λ := by
    filter_upwards [b.eventuallyEq_one] with Λ hΛ Q
    simp [d, hΛ]
  refine ⟨⟨d, ⟨?_, ?_⟩, ?_, he⟩⟩
  · intro Q hQ
    rw [contDiff_iff_contDiffAt]
    intro Λ
    by_cases hΛ : Λ ∈ Metric.closedBall (0 : StrongDual ℝ a) r
    · exact b.contDiffAt.smul (h hΛ Q hQ).contDiffAt
    · apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hΛ] with μ hμ
      have hr' : b.rOut ≤ dist μ 0 :=
        le_of_not_ge (show ¬dist μ 0 ≤ r from hμ)
      simp [d, b.zero_of_le_dist hr']
  · intro Q hQ Q' hQ' v hv Λ hΛ
    simp only [d, hw Q hQ Q' hQ' v hv Λ hΛ]
  · intro U hU y hy
    apply (hc U hU y hy).congr'
    filter_upwards [(inner_approach R a).eventually he] with x hx
    simp only [cQM, hx]

omit [FiniteDimensional ℝ E] in
private theorem analytic_half {f : ℝ → ℂ} {t : ℝ} (hf : AnalyticAt ℝ f t)
    (v : a) : AnalyticAt ℝ (fun Λ : StrongDual ℝ a => shift f t (Λ v / 2)) 0 := by
  let ev : StrongDual ℝ a →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have he : AnalyticAt ℝ (fun Λ : StrongDual ℝ a => Λ v) 0 :=
    ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := StrongDual ℝ a) (F := ℝ) ev 0
  have ht : AnalyticAt ℝ (fun Λ : StrongDual ℝ a => t + Λ v / 2) 0 :=
    analyticAt_const.add he.div_const
  exact analyticAt_const.mul (hf.comp_of_eq ht (by simp))

variable [MeasurableSpace E] [BorelSpace E]

/-- At a regular spectral parameter the same cut-off works on every intermediate Levi.
The limits are the continued coefficients on the projected parameters. -/
theorem partial_representative (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hP : P ∈ parabolics R a) (hL : L ∈ leviSpaces R a)
    {F : E → PartialL} (hF : ∀ β ∈ P, (F β).FiniteOrder)
    {x : ↥(a ⊓ Lᗮ)} (hx : x ∈ regularSet R a (fun β => (F β).domain) L) :
    Nonempty (Representative (subsystem R L) a
      (family a (P ∩ subsystem R L) (partialRatios F) x)
      (values a (partialCoefficient R a P F) x)) := by
  obtain ⟨hS, ha', hz⟩ := subsystem_geometry hR ha hL
  have hsub : subsystem R L = subsystem R (centralSpace (subsystem R L)) := by rw [hz]
  have hp : P ∩ subsystem R L ∈ parabolics (subsystem R L) a := by
    obtain ⟨y, hy⟩ := exists_regular_point R L
    rw [subsystem_eq hR hy]
    exact inter_leviRoots_mem_parabolics hP
  have hx' := regular_coordinate hP ((mem_leviSpaces_iff hR ha L).mp hL).1 hx
  have hn := (regular_partial F).normalized hp hx'
  apply representative_of_analytic
  · intro Q _
    unfold family rootProduct
    refine Finset.analyticAt_fun_prod _ fun β hβ => ?_
    have ht := ((F β).analytic_ratio (hx' β hβ)).1
    by_cases h : β ∈ Q
    · simp only [ite_eq_left h]
      exact analytic_half ht _
    · simp only [ite_eq_right h]
      exact analytic_half ((Complex.conjCLE.toContinuousLinearMap.analyticAt _).comp ht) _
  · intro Q _ Q' _ v hv Λ hΛ
    refine Finset.prod_congr rfl fun β hβ => ?_
    obtain ⟨hm, _, _, hf, _, hg⟩ := hn β hβ
    by_cases he : ∃ t : ℝ, restrictedRoot a β = t • v
    · obtain ⟨t, ht⟩ := he
      by_cases hb : β ∈ Q <;> by_cases hb' : β ∈ Q' <;> simp [ht, hΛ, hb, hb', hf, hg]
    · simp [hv.2.2 β hm (not_exists.mp he)]
  · intro U hU y hy
    obtain ⟨hu, hlu⟩ := subsystem_levi hR ha hL hU
    have eq := (extends_partial hR ha hP hF U hu).2 (regularSet_project hlu hx)
    unfold values
    rw [← eq]
    exact family_limits hS ha' hsub hn U hU y hy

end Langlands.TraceFormula.Ordinary.ChamberSplitting
