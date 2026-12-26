import Langlands.TraceFormula.Ordinary.WeightedCharacter.RegularNormalization
import Langlands.TraceFormula.Ordinary.WeightedCharacter.RootCorrectionProof
import Langlands.LinearAlgebra.GMFamilyOrthogonalSetLimitIntegral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Comparing normalized chamber sums by rank-one corrections -/

noncomputable section
open Filter Langlands.GMFamily Classical
open scoped Topology ContDiff

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R A : Finset E} {a : Submodule ℝ E}
    {c d : Finset E → StrongDual ℝ a → ℂ}

/-- A single cutoff extends all chamber functions, preserving wall agreement. -/
theorem IsFamilyGerm.of_analytic (hc : ∀ S ∈ parabolics R a, AnalyticAt ℝ (c S) 0)
    (hw : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ S ∈ parabolics R a, ∀ T ∈ parabolics R a,
      ∀ v : a, IsAdjacentAlong R a S T v → Λ v = 0 → c S Λ = c T Λ) :
    IsFamilyGerm R a c := by
  have he : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ S ∈ parabolics R a, AnalyticAt ℝ (c S) Λ :=
    (eventually_all_finset _).mpr fun S hS => (hc S hS).eventually_analyticAt
  have basis := Metric.nhds_basis_closedBall (x := (0 : StrongDual ℝ a))
  obtain ⟨r, hr, hb⟩ := basis.eventually_iff.mp (he.and hw)
  let b : ContDiffBump (0 : StrongDual ℝ a) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hz (Λ : StrongDual ℝ a) (h : Λ ∉ Metric.closedBall 0 r) : b Λ = 0 :=
    b.zero_of_le_dist (not_le.mp (mt Metric.mem_closedBall.mpr h)).le
  refine ⟨fun S Λ => b Λ • c S Λ, ⟨?_, ?_⟩, ?_⟩
  · intro S hS
    apply contDiff_iff_contDiffAt.mpr
    intro Λ
    by_cases h : Λ ∈ Metric.closedBall 0 r
    · exact b.contDiffAt.smul (((hb h).1 S hS).contDiffAt)
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds h] with x hx
    simp only [hz x hx, zero_smul]
  · intro S hS T hT v hv Λ hΛ
    by_cases h : Λ ∈ Metric.closedBall 0 r
    · exact congrArg (b Λ • ·) ((hb h).2 S hS T hT v hv hΛ)
    · simp only [hz Λ h, zero_smul]
  · filter_upwards [b.eventuallyEq_one] with Λ hΛ
    intro S _
    simp [show b Λ = 1 from hΛ]

theorem IsFamilyGerm.mul (hc : IsFamilyGerm R a c) (hd : IsFamilyGerm R a d) :
    IsFamilyGerm R a (familyMul a c d) := by
  obtain ⟨c', hc', ec⟩ := hc
  obtain ⟨d', hd', ed⟩ := hd
  refine ⟨_, isFamily_mul hc' hd', ?_⟩
  filter_upwards [ec, ed] with Λ hcΛ hdΛ
  intro S hS
  simp only [familyMul, hcΛ _ hS, hdΛ _ hS]

/-- A choice of two analytic factors on opposite sides of each root wall. -/
theorem branch_product_germ (a : Submodule ℝ E) (hA : A ⊆ R) (p q : E → ℝ → ℂ)
    (h : ∀ α ∈ A, AnalyticAt ℝ (p α) 0 ∧ AnalyticAt ℝ (q α) 0 ∧ p α 0 = q α 0) :
    IsFamilyGerm R a (fun S Λ => ∏ α ∈ A,
      if α ∈ S then p α (Λ (restrictedRoot a α)) else q α (Λ (restrictedRoot a α))) := by
  apply IsFamilyGerm.of_analytic
  · intro S _
    apply Finset.analyticAt_fun_prod
    intro α hα
    let l : StrongDual ℝ a →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (restrictedRoot a α)
    have hl := ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := StrongDual ℝ a) (F := ℝ) l 0
    by_cases hm : α ∈ S
    · simp only [ite_eq_left hm]
      exact (h α hα).1.comp_of_eq hl (map_zero l)
    · simp only [ite_eq_right hm]
      exact (h α hα).2.1.comp_of_eq hl (map_zero l)
  · refine Eventually.of_forall fun Λ S _ T _ v hv hΛ => Finset.prod_congr rfl ?_
    intro α hα
    by_cases he : ∃ t : ℝ, restrictedRoot a α = t • v
    · obtain ⟨t, ht⟩ := he
      simp [ht, hΛ, (h α hα).2.2]
    · simp only [hv.2.2 α (hA hα) (not_exists.mp he)]

theorem IsFamilyGerm.correct_analytic (hc : IsFamilyGerm R a c) (hA : A ⊆ R)
    (p : E → ℝ → ℂ) (hp : ∀ α ∈ A, AnalyticAt ℝ (p α) 0 ∧ p α 0 = 1) :
    IsFamilyGerm R a (correct a A p c) :=
  (branch_product_germ a hA p (fun _ _ => 1)
    (fun α hα => ⟨(hp α hα).1, analyticAt_const, (hp α hα).2⟩)).mul hc

namespace RegularFactors

variable {f g μ : ℝ → ℂ}

theorem mu_unit (h : RegularFactors f g μ) : AnalyticAt ℝ μ 0 ∧ μ 0 ≠ 0 := by
  obtain ⟨hf, hg, hf0, hg0, he⟩ := h
  have hne := mul_ne_zero hf0 hg0
  have he' : μ =ᶠ[𝓝 0] fun t => (f t * g t)⁻¹ := he
  exact ⟨(analyticAt_congr he').mpr ((hf.mul hg).inv hne),
    he'.eq_of_nhds.symm ▸ inv_ne_zero hne⟩

private theorem rel_half (hf : AnalyticAt ℝ f 0) (h0 : f 0 ≠ 0) :
    AnalyticAt ℝ (fun t => relShift f (t / 2)) 0 ∧ relShift f (0 / 2) = 1 := by
  refine ⟨AnalyticAt.mul analyticAt_const ?_, by simp [relShift, inv_mul_cancel₀ h0]⟩
  exact hf.comp_of_eq (f := fun t : ℝ => t / 2) analyticAt_id.div_const (zero_div _)

theorem compare (h : RegularFactors f g μ) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      halfCorrection f t * relShift μ (t / 2) =
        relShift f (t / 2) / relShift g (t / 2) * (relShift f t)⁻¹ ∧
      relShift g (t / 2) ≠ 0 := by
  obtain ⟨hf, hg, hf0, hg0, he⟩ := h
  have ht : Tendsto (fun t : ℝ => t / 2) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).div_const 2
  have h0 := he.self_of_nhds
  filter_upwards [ht.eventually he, ht.eventually (hf.continuousAt.eventually_ne hf0),
    ht.eventually (hg.continuousAt.eventually_ne hg0),
    hf.continuousAt.eventually_ne hf0] with t htμ htf htg hft
  constructor
  · simp only [halfCorrection, relShift, h0, htμ]
    field_simp
  · exact mul_ne_zero (inv_ne_zero hg0) htg

end RegularFactors

namespace Normalization

variable {f g μ : E → ℝ → ℂ}

private def common (a : Submodule ℝ E) (A : Finset E) (g : E → ℝ → ℂ)
    (Λ : StrongDual ℝ a) : ℂ :=
  ∏ α ∈ A, relShift (g α) (Λ (restrictedRoot a α) / 2)

private theorem common_limit (a : Submodule ℝ E)
    (h : ∀ α ∈ A, RegularFactors (f α) (g α) (μ α)) :
    Tendsto (common a A g) (𝓝 0) (𝓝 1) := by
  have ht : Tendsto (common a A g) (𝓝 0) (𝓝 (∏ _α ∈ A, (1 : ℂ))) := by
    apply tendsto_finsetProd
    intro α hα
    obtain ⟨hh, h1⟩ := RegularFactors.rel_half (h α hα).2.1 (h α hα).2.2.2.1
    let l : StrongDual ℝ a →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (restrictedRoot a α)
    have hl : Tendsto l (𝓝 0) (𝓝 0) := by simpa only [map_zero] using l.continuous.tendsto 0
    rw [← h1]
    exact hh.continuousAt.tendsto.comp hl
  simpa only [Finset.prod_const_one] using ht

private theorem comparison (c : Finset E → StrongDual ℝ a → ℂ)
    (h : ∀ α ∈ A, RegularFactors (f α) (g α) (μ α)) :
    ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ S : Finset E,
      correct a A (fun α => halfCorrection (f α)) (muNormalize a A μ c) S Λ =
        quotientNormalize a A f g c S Λ ∧
      familyMul a (oppositeShift a A f g) (rNormalize a A f c) S Λ =
        common a A g Λ * quotientNormalize a A f g c S Λ := by
  let l (α : E) : StrongDual ℝ a →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (restrictedRoot a α)
  have hall : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ α ∈ A,
      halfCorrection (f α) (l α Λ) * relShift (μ α) (l α Λ / 2) =
        relShift (f α) (l α Λ / 2) / relShift (g α) (l α Λ / 2) *
          (relShift (f α) (l α Λ))⁻¹ ∧ relShift (g α) (l α Λ / 2) ≠ 0 := by
    refine (eventually_all_finset A).mpr fun α hα => ?_
    have hl : Tendsto (l α) (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using (l α).continuous.tendsto 0
    exact hl.eventually (h α hα).compare
  filter_upwards [hall] with Λ hΛ
  intro S
  constructor
  · unfold muNormalize quotientNormalize rNormalize correct
    rw [← mul_assoc, ← Finset.prod_mul_distrib, ← mul_assoc, ← Finset.prod_mul_distrib]
    refine congrArg (· * c S Λ) (Finset.prod_congr rfl fun α hα => ?_)
    by_cases hm : α ∈ S
    · simp only [ite_eq_left hm]
      exact (hΛ α hα).1
    · simp [hm]
  · unfold familyMul oppositeShift common quotientNormalize correct
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    refine congrArg (· * rNormalize a A f c S Λ) (Finset.prod_congr rfl fun α hα => ?_)
    by_cases hm : α ∈ S
    · simp only [ite_eq_left hm]
      exact (mul_div_cancel₀ _ (hΛ α hα).2).symm
    · simp [hm]

theorem shift_limit (h : ∀ α ∈ A, RegularFactors (f α) (g α) (μ α))
    {z : ℂ} (hz : HasWeight R a (quotientNormalize a A f g c) z) :
    HasWeight R a (familyMul a (oppositeShift a A f g) (rNormalize a A f c)) z := by
  unfold HasWeight at hz ⊢
  have ht := ((common_limit a h).mono_left nhdsWithin_le_nhds).mul hz
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [(comparison c h).filter_mono nhdsWithin_le_nhds] with Λ hΛ
  simp only [cM, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [(hΛ S).2, mul_assoc]

theorem paired (hR : IsRootSet R) (ha : IsLeviSpace R a) (hA : A ⊆ R)
    (hc : IsFamilyGerm R a c) (hd : IsFamilyGerm R a d)
    (hm : ∀ α ∈ A, μ α 0 ≠ 0 ∧ DifferentiableAt ℝ (μ α) 0)
    {z : ℂ} (hz : HasWeight R a (familyMul a c d) z) :
    HasWeight R a (familyMul a (muNormalize a A μ c) (dualMuNormalize a A μ d)) z := by
  have hp := (((rootCorrection R a hR ha _ (hc.mul hd)).2 z hz A hA).2 μ hm).2
  apply hp.congr
  refine Eventually.of_forall fun Λ S _ => ?_
  unfold familyMul muNormalize dualMuNormalize correct
  rw [mul_mul_mul_comm (∏ α ∈ A, if α ∈ S then relShift (μ α)
    (Λ (restrictedRoot a α) / 2) else 1) (c S Λ), ← Finset.prod_mul_distrib]
  refine congrArg (· * (c S Λ * d S Λ)) (Finset.prod_congr rfl fun α _ => ?_)
  by_cases hm : α ∈ S <;> simp [hm, pairedCorrection, relShift]

theorem opposite_germ (a : Submodule ℝ E) (hA : A ⊆ R)
    (h : ∀ α ∈ A, RegularFactors (f α) (g α) (μ α)) :
    IsFamilyGerm R a (oppositeShift a A f g) := by
  let p (α : E) (t : ℝ) := relShift (f α) (t / 2)
  let q (α : E) (t : ℝ) := relShift (g α) (t / 2)
  have he : oppositeShift a A f g = (fun S Λ => ∏ α ∈ A,
      if α ∈ S then p α (Λ (restrictedRoot a α)) else q α (Λ (restrictedRoot a α))) := by
    funext S Λ
    exact Finset.prod_congr rfl fun α _ => by by_cases hm : α ∈ S <;> simp [hm, p, q]
  rw [he]
  apply branch_product_germ a hA p q
  intro α hα
  obtain ⟨hf, hg, hf0, hg0, -⟩ := h α hα
  obtain ⟨hp, hp0⟩ := RegularFactors.rel_half hf hf0
  obtain ⟨hq, hq0⟩ := RegularFactors.rel_half hg hg0
  exact ⟨hp, hq, hp0.trans hq0.symm⟩

end Normalization

open Normalization in
theorem regularNormalization : RegularNormalizationStatement.{u} := by
  intro E _ _ _ R a hR ha A hA f g μ h c hc
  have hr : IsFamilyGerm R a (rNormalize a A f c) := by
    apply hc.correct_analytic hA
    intro α hα
    have hf : AnalyticAt ℝ (relShift (f α)) 0 := analyticAt_const.mul (h α hα).1
    have h0 : relShift (f α) 0 = 1 := inv_mul_cancel₀ (h α hα).2.2.1
    exact ⟨hf.inv (by rw [h0]; exact one_ne_zero), by rw [h0, inv_one]⟩
  have hm : IsFamilyGerm R a (muNormalize a A μ c) := by
    apply hc.correct_analytic hA
    intro α hα
    exact RegularFactors.rel_half (h α hα).mu_unit.1 (h α hα).mu_unit.2
  refine ⟨hr, hm, opposite_germ a hA h, ?_, ?_⟩
  · obtain ⟨z, hz, -⟩ := hm.existsUnique_weight hR ha
    have hp := (((rootCorrection R a hR ha _ hm).2 z hz A hA).2 f
      (fun α hα => ⟨(h α hα).2.2.1, (h α hα).1.differentiableAt⟩)).1
    have hq : HasWeight R a (quotientNormalize a A f g c) z :=
      hp.congr ((comparison c h).mono fun _ he S _ => (he S).1)
    exact ⟨z, hz, hq, shift_limit h hq⟩
  · intro d hd z hz
    exact paired hR ha hA hc hd
      (fun α hα => ⟨(h α hα).mu_unit.2, (h α hα).mu_unit.1.differentiableAt⟩) hz

end Langlands.TraceFormula.Ordinary.WeightedCharacter
