import Langlands.TraceFormula.Ordinary.ChamberRatios

/-! # Correcting the fixed-parabolic outside scalar to the half shifts -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Langlands.GMFamily Filter Classical
open scoped Topology ContDiff

namespace Langlands.TraceFormula.Ordinary.ChamberSplitting

open OutsideSplitting OutsideRatios

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R P : Finset E} {a : Submodule ℝ E}

/-- The two directional ratios at a fixed regular point, as functions of
an increment in the same signed real coordinate. -/
structure ShiftRatios (P : Finset E) where
  pos : E → ℝ → ℂ
  neg : E → ℝ → ℂ
  regular : ∀ α ∈ P, AnalyticAt ℝ (pos α) 0 ∧ pos α 0 = 1 ∧
    AnalyticAt ℝ (neg α) 0 ∧ neg α 0 = 1

namespace ShiftRatios

variable (s : ShiftRatios P) (a)

/-- The relative shift of the Plancherel factor at half the increment. -/
def density (α : E) (v : ℝ) : ℂ := (s.pos α (v / 2) * s.neg α (v / 2))⁻¹

/-- Fixed base chamber. Only changes of sign contribute. -/
def fixed : Family a := rootProduct a P (fun _ _ => 1)
  (fun α v => s.neg α v * s.density α v)

/-- The opposite-parabolic ratios at half the increment. -/
def opposite : Family a := rootProduct a P (fun α v => s.pos α (v / 2))
  (fun α v => s.neg α (v / 2))

/-- The chamber-independent product of the two half shifts. -/
def common (Λ : StrongDual ℝ a) : ℂ :=
  ∏ α ∈ P, s.pos α (Λ (restrictedRoot a α) / 2) * s.neg α (Λ (restrictedRoot a α) / 2)

/-- The remaining factor is the reciprocal correction for the inverse
negative ratios. Its face limits are those of the constant family. -/
def adjust : Family a := fun Q Λ =>
  s.common a Λ * correction a P (fun α v => (s.neg α v)⁻¹) Q Λ

omit [FiniteDimensional ℝ E] in
private theorem ev (v : a) : AnalyticAt ℝ (fun Λ : StrongDual ℝ a => Λ v) 0 :=
  ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := StrongDual ℝ a) (F := ℝ)
    (ContinuousLinearMap.apply ℝ ℝ v) 0

private theorem common_analytic : AnalyticAt ℝ (s.common a) 0 := by
  refine Finset.analyticAt_fun_prod _ fun α hα => ?_
  obtain ⟨hp, _, hn, _⟩ := s.regular α hα
  exact (hp.comp_of_eq (ev a _).div_const (by simp)).mul
    (hn.comp_of_eq (ev a _).div_const (by simp))

private theorem common_zero : s.common a 0 = 1 := by
  apply Finset.prod_eq_one
  intro α hα
  obtain ⟨_, hp, _, hn⟩ := s.regular α hα
  simp [hp, hn]

theorem adjust_mul_fixed : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ Q,
    s.adjust a Q Λ * s.fixed a Q Λ = s.opposite a Q Λ := by
  have hv : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ α ∈ P,
      s.pos α (Λ (restrictedRoot a α) / 2) ≠ 0 ∧ s.neg α (Λ (restrictedRoot a α) / 2) ≠ 0 ∧
      s.neg α (Λ (restrictedRoot a α)) ≠ 0 := by
    refine (eventually_all_finset _).mpr fun α hα => ?_
    obtain ⟨hp, hp0, hn, hn0⟩ := s.regular α hα
    have ht := (ev a (restrictedRoot a α)).continuousAt
    have ht' := ht.div_const (2 : ℝ)
    refine ((hp.continuousAt.comp_of_eq ht' (by simp)).eventually_ne ?_).and
      (((hn.continuousAt.comp_of_eq ht' (by simp)).eventually_ne ?_).and
        ((hn.continuousAt.comp_of_eq ht (by simp)).eventually_ne ?_)) <;>
      simp [hp0, hn0]
  filter_upwards [hv] with Λ hΛ Q
  unfold adjust common correction fixed opposite rootProduct
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α hα => ?_
  obtain ⟨hp, hn, hf⟩ := hΛ α hα
  by_cases hm : α ∈ Q <;> simp only [correctionFactor, density, hm, ite_true, ite_false] <;>
    field_simp

variable {a}

theorem representative (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a) :
    Nonempty (Representative R a (s.adjust a) (unitValues a)) := by
  apply representative_of_analytic
  · intro Q _
    refine (s.common_analytic a).mul (Finset.analyticAt_fun_prod _ fun α hα => ?_)
    obtain ⟨_, _, hn, hn0⟩ := s.regular α hα
    have hi := hn.inv (by simp [hn0])
    have hv := ev a (restrictedRoot a α)
    unfold correctionFactor
    by_cases hm : α ∈ Q
    · simp only [ite_eq_left hm]
      exact hi.comp_of_eq hv.div_const (by simp)
    · simp only [ite_eq_right hm]
      exact (hi.comp_of_eq hv (by simp)).div (hi.comp_of_eq hv.div_const (by simp))
        (by simp [hn0])
  · intro Q _ Q' _ v hv Λ hΛ
    apply congrArg (s.common a Λ * ·)
    refine Finset.prod_congr rfl fun α hα => ?_
    by_cases he : ∃ t : ℝ, restrictedRoot a α = t • v
    · obtain ⟨t, ht⟩ := he
      simp [correctionFactor, ht, hΛ, (s.regular α hα).2.2.2]
    · simp only [correctionFactor, hv.2.2 α (chamber_root hP hα).1 (not_exists.mp he)]
  · have hc := correction_limits hR ha hP (fun α v => (s.neg α v)⁻¹) (by
      intro α hα
      obtain ⟨_, _, hn, hn0⟩ := s.regular α hα
      exact ⟨(hn.inv (by simp [hn0])).differentiableAt, by simp [hn0]⟩)
    intro U hU y hy
    have ht := ((s.common_analytic a).continuousAt.tendsto.comp (inner_approach R a)).mul
      (hc U hU y hy)
    rw [s.common_zero, one_mul] at ht
    apply ht.congr'
    filter_upwards with x
    simp only [Function.comp_apply, cQM, adjust, Finset.mul_sum, mul_assoc]

end ShiftRatios
end Langlands.TraceFormula.Ordinary.ChamberSplitting
