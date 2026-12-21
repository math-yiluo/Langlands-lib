import Langlands.TraceFormula.Ordinary.WeightedCharacter.RootCorrection
import Langlands.LinearAlgebra.GMFamilyGenericDisplacement
import Langlands.LinearAlgebra.GMFamilySmoothExtension
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! # First-order cancellation in the weighted limit -/

noncomputable section

open Classical Filter Langlands.GMFamily
open scoped Topology ContDiff

universe u

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

section Limits

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E} {c : Finset E → StrongDual ℝ a → ℂ} {z w : ℂ}

/-- The domain of the chamber fractions is dense, also when there are no walls. -/
theorem dense_theta_domain (hR : IsRootSet R) (ha : IsLeviSpace R a) :
    Dense {Λ : StrongDual ℝ a | ∀ S ∈ parabolics R a, theta a S Λ ≠ 0} := by
  let s := R.filter (fun α => restrictedRoot a α ≠ 0)
  let l : E → StrongDual ℝ a →L[ℝ] ℝ := fun α => ContinuousLinearMap.apply ℝ ℝ (restrictedRoot a α)
  have hn : ∀ α ∈ s, l α ≠ 0 := by
    intro α hα he
    exact (real_inner_self_pos.mpr (Finset.mem_filter.mp hα).2).ne'
      (DFunLike.congr_fun he (innerSL ℝ (restrictedRoot a α)))
  refine (dense_nonzero_forms (V := StrongDual ℝ a) s l hn).mono ?_
  intro Λ hΛ S hS
  exact theta_ne_zero_of_offWalls hR ha (Finset.Subset.refl R) hS
    (fun α hα hne => hΛ α (Finset.mem_filter.mpr ⟨hα, hne⟩))

theorem HasWeight.unique (hz : HasWeight R a c z) (hw : HasWeight R a c w)
    (hR : IsRootSet R) (ha : IsLeviSpace R a) : z = w := by
  have := mem_closure_iff_nhdsWithin_neBot.mp (dense_theta_domain hR ha 0)
  exact tendsto_nhds_unique hz hw

theorem HasWeight.congr {d : Finset E → StrongDual ℝ a → ℂ} (hz : HasWeight R a c z)
    (h : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ S ∈ parabolics R a, c S Λ = d S Λ) :
    HasWeight R a d z := by
  refine Tendsto.congr' ?_ hz
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with Λ hΛ
  exact Finset.sum_congr rfl fun S hS => congrArg (· * _) (hΛ S hS)

theorem IsFamilyGerm.existsUnique_weight (hc : IsFamilyGerm R a c)
    (hR : IsRootSet R) (ha : IsLeviSpace R a) : ∃! z, HasWeight R a c z := by
  obtain ⟨d, hd, he⟩ := hc
  obtain ⟨f, hf, hfd⟩ := smoothExtension R a hR ha d hd
  have h : HasWeight R a d (f 0) := by
    refine (hf.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    exact eventually_mem_nhdsWithin.mono fun Λ hΛ => hfd Λ hΛ
  have hc' : HasWeight R a c (f 0) := h.congr (he.mono fun Λ hΛ S hS => (hΛ S hS).symm)
  exact ⟨_, hc', fun _ hw => hw.unique hc' hR ha⟩

/-- Insert the linear coordinate only on the positive side of a root wall. -/
private def linearChamber (a : Submodule ℝ E) (α : E) (c : Finset E → StrongDual ℝ a → ℂ)
    (S : Finset E) (Λ : StrongDual ℝ a) : ℂ :=
  if α ∈ S then (Λ (restrictedRoot a α) : ℂ) * c S Λ else 0

private theorem linearChamber_germ (hc : IsFamilyGerm R a c) {α : E} (hα : α ∈ R) :
    IsFamilyGerm R a (linearChamber a α c) := by
  obtain ⟨d, hd, he⟩ := hc
  refine ⟨linearChamber a α d, ⟨?_, ?_⟩, ?_⟩
  · intro S hS
    by_cases hm : α ∈ S
    · unfold linearChamber
      simp only [ite_eq_left hm]
      exact (Complex.ofRealCLM.contDiff.comp
        (ContinuousLinearMap.apply ℝ ℝ (restrictedRoot a α)).contDiff).mul (hd.1 S hS)
    · unfold linearChamber
      simp only [ite_eq_right hm]
      exact contDiff_const
  · intro S hS T hT v hv Λ hΛ
    by_cases h : ∃ t : ℝ, restrictedRoot a α = t • v
    · obtain ⟨t, ht⟩ := h
      simp [linearChamber, ht, hΛ]
    · have hi := hv.2.2 α hα (not_exists.mp h)
      simp only [linearChamber, hi, hd.2 S hS T hT v hv Λ hΛ]
  · exact he.mono fun Λ hΛ S hS => by simp only [linearChamber, hΛ S hS]

private theorem slope_limit {g : ℝ → ℂ} (h0 : g 0 = 1) (hg : HasDerivAt g 0 0) :
    Tendsto (fun t : ℝ => (t : ℂ)⁻¹ * (g t - 1)) (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt (fun t : ℝ => (t : ℂ)⁻¹ * (g t - 1)) 0 := by
    rw [continuousAt_iff_punctured_nhds]
    simpa only [zero_add, h0, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_zero,
      inv_zero, zero_mul] using hg.tendsto_slope_zero
  simpa using h.tendsto

private theorem insert_formula {s : Finset E} {α : E} (hn : α ∉ s) (g : E → ℝ → ℂ)
    (h0 : g α 0 = 1) (Λ : StrongDual ℝ a) :
    cM R a (correct a (insert α s) g c) Λ = cM R a (correct a s g c) Λ +
      ((Λ (restrictedRoot a α) : ℂ)⁻¹ * (g α (Λ (restrictedRoot a α)) - 1)) *
      cM R a (correct a s g (linearChamber a α c)) Λ := by
  unfold cM
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [correct, Finset.prod_insert hn, linearChamber]
  by_cases hm : α ∈ S
  · simp only [ite_eq_left hm]
    by_cases h : Λ (restrictedRoot a α) = 0
    · simp [h, h0]
    · have hn' : (Λ (restrictedRoot a α) : ℂ) ≠ 0 := by exact_mod_cast h
      field_simp
      ring
  · simp [hm]

/-- The induction also applies to the family with the linear chamber factor inserted.
Thus the other root corrections need only have the prescribed first derivative at zero. -/
theorem HasWeight.correct_of_deriv_zero (hz : HasWeight R a c z) (hR : IsRootSet R)
    (ha : IsLeviSpace R a) (hc : IsFamilyGerm R a c) {s : Finset E} (hs : s ⊆ R)
    (g : E → ℝ → ℂ) (hg : ∀ α ∈ s, g α 0 = 1 ∧ HasDerivAt (g α) 0 0) :
    HasWeight R a (correct a s g c) z := by
  induction s using Finset.induction_on generalizing c z with
  | empty => exact hz.congr (Eventually.of_forall fun Λ S _ => by simp [correct])
  | @insert α s hn ih =>
    obtain ⟨hα, hs'⟩ := Finset.insert_subset_iff.mp hs
    have hg' := fun β (hβ : β ∈ s) => hg β (Finset.mem_insert_of_mem hβ)
    obtain ⟨h0, hd⟩ := hg α (Finset.mem_insert_self _ _)
    have h₁ := ih hz hc hs' hg'
    have hl := linearChamber_germ hc hα
    obtain ⟨w, hw, -⟩ := hl.existsUnique_weight hR ha
    have h₂ := ih hw hl hs' hg'
    have he : Tendsto (fun Λ : StrongDual ℝ a => Λ (restrictedRoot a α)) (𝓝 0) (𝓝 0) := by
      let ev : StrongDual ℝ a →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (restrictedRoot a α)
      have hv := ev.continuous.tendsto 0
      rw [map_zero] at hv
      exact hv
    have ht := (slope_limit h0 hd).comp he
    unfold HasWeight at h₁ h₂ ⊢
    have hh := h₁.add ((ht.mono_left nhdsWithin_le_nhds).mul h₂)
    rw [zero_mul, add_zero] at hh
    exact hh.congr' (Eventually.of_forall fun Λ => (insert_formula hn g h0 Λ).symm)

end Limits

/-- The normalized full shift cancels the two half shifts to first order.
The half shifts in opposite directions cancel one another as well. -/
theorem correction_jets {f : ℝ → ℂ} (h0 : f 0 ≠ 0) (hf : DifferentiableAt ℝ f 0) :
    (halfCorrection f 0 = 1 ∧ HasDerivAt (halfCorrection f) 0 0) ∧
    (pairedCorrection f 0 = 1 ∧ HasDerivAt (pairedCorrection f) 0 0) := by
  let d (t : ℝ) := (f 0)⁻¹ * f t
  let b := (f 0)⁻¹ * deriv f 0
  have hd0 : d 0 = 1 := inv_mul_cancel₀ h0
  have hd : HasDerivAt d b 0 := hf.hasDerivAt.const_mul _
  have hs := (hasDerivAt_id' (0 : ℝ)).div_const 2
  have hp : HasDerivAt (fun t => d (t / 2)) ((1 / 2 : ℝ) • b) 0 :=
    hd.scomp_of_eq 0 hs (by simp)
  have hn : HasDerivAt (fun t => d (-(t / 2))) ((-(1 / 2) : ℝ) • b) 0 :=
    hd.scomp_of_eq 0 hs.neg (by simp)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [halfCorrection, inv_mul_cancel₀ h0]
  · have hi := hd.fun_inv (by simp [hd0])
    convert hi.fun_mul (hp.fun_pow 2) using 1
    · rfl
    simp [hd0, Complex.real_smul]
  · simp [pairedCorrection, inv_mul_cancel₀ h0]
  · convert hp.fun_mul hn using 1
    · rfl
    simp [hd0, Complex.real_smul]

theorem rootCorrection : RootCorrectionStatement.{u} := by
  intro E _ _ _ R a hR ha c hc
  refine ⟨hc.existsUnique_weight hR ha, ?_⟩
  intro z hz s hs
  refine ⟨hz.correct_of_deriv_zero hR ha hc hs, ?_⟩
  intro f hf
  have hj := fun α hα => correction_jets (hf α hα).1 (hf α hα).2
  exact ⟨hz.correct_of_deriv_zero hR ha hc hs _ (fun α hα => (hj α hα).1),
    hz.correct_of_deriv_zero hR ha hc hs _ (fun α hα => (hj α hα).2)⟩

end Langlands.TraceFormula.Ordinary.WeightedCharacter
