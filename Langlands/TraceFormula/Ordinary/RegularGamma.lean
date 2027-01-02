import Langlands.TraceFormula.Ordinary.PhaseRay

/-! # Regularization of conjugate gamma quotients at arbitrary real shifts -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Complex
open scoped ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.gammaPhase

/-- The factor from a single recurrence, with cancellation at shift zero. -/
def step (a x : ℝ) : ℂ :=
  if a = 0 then -1 else ((a : ℂ) - x * I) / (a + x * I)

/-- Apply the recurrence until the parameter lies in the right half-plane. -/
def shifted (a : ℝ) : ℕ → ℝ → ℂ
  | 0, x => gammaPhase a x
  | n + 1, x => step a x * shifted (a + 1) n x

private theorem recurrence (a x : ℝ) (h : Gamma ((a : ℂ) + x * I) ≠ 0) :
    step a x * gammaPhase (a + 1) x = gammaPhase a x := by
  have hp : (a : ℂ) + x * I ≠ 0 := fun he => h (by rw [he, Gamma_zero])
  have hc : (a : ℂ) - x * I = conj ((a : ℂ) + x * I) := by simp [sub_eq_add_neg]
  have hm : (a : ℂ) - x * I ≠ 0 := by rw [hc]; exact (map_ne_zero _).mpr hp
  have he : step a x = ((a : ℂ) - x * I) / (a + x * I) := by
    by_cases ha : a = 0
    · subst a
      simp only [step, ite_true, ofReal_zero, zero_add, zero_sub]
      rw [neg_div, div_self (by simpa using hp)]
    · simp [step, ha]
  unfold gammaPhase
  rw [he, ofReal_add, ofReal_one, add_right_comm, add_sub_right_comm,
    Gamma_add_one _ hp, Gamma_add_one _ hm, mul_div_mul_comm, ← mul_assoc,
    div_mul_div_cancel₀ hp, div_self hm, one_mul]

theorem shifted_eq {a x : ℝ} (n : ℕ) (h : Gamma ((a : ℂ) + x * I) ≠ 0) :
    shifted a n x = gammaPhase a x := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have hp : (a : ℂ) + x * I ≠ 0 := fun he => h (by rw [he, Gamma_zero])
    have hn : Gamma (((a + 1 : ℝ) : ℂ) + x * I) ≠ 0 := by
      rw [ofReal_add, ofReal_one, add_right_comm, Gamma_add_one _ hp]
      exact mul_ne_zero hp h
    rw [shifted, ih hn, recurrence a x h]

theorem independent {a : ℝ} {n m : ℕ} (hn : 0 < a + n) (hm : 0 < a + m) (x : ℝ) :
    shifted a n x = shifted a m x := by
  induction n generalizing a m with
  | zero =>
    exact (shifted_eq m (by apply Gamma_ne_zero_of_re_pos; simpa using hn)).symm
  | succ n ih =>
    cases m with
    | zero => exact shifted_eq _ (by apply Gamma_ne_zero_of_re_pos; simpa using hm)
    | succ m =>
      push_cast at hn hm
      rw [shifted, shifted, ih (a := a + 1) (m := m) (by linarith) (by linarith)]

private theorem exists_shift (a : ℝ) : ∃ n : ℕ, 0 < a + n := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-a)
  exact ⟨n, by linarith⟩

def regular (a x : ℝ) : ℂ := shifted a (exists_shift a).choose x

theorem regular_eq {a x : ℝ} (h : Gamma ((a : ℂ) + x * I) ≠ 0) :
    regular a x = gammaPhase a x := shifted_eq _ h

variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y] {p : X → Y}
  {u : X → ℝ} (hu : Measurable u) (hb : PolynomialBound p u) (d : ℝ)

section
include hu hb

theorem step_control (a : ℝ) : PhaseRay p (fun x t => step a (u x + t * d)) := by
  by_cases ha : a = 0
  · simpa [step, ha] using (PhaseRay.const p (c := -1) (by simp))
  have hn (t : ℝ) : (a : ℂ) + t * I ≠ 0 := by
    intro he
    exact ha (by simpa using congrArg Complex.re he)
  refine ⟨?_, fun x => ?_⟩
  · let P : Polynomial ℂ := Polynomial.C (a : ℂ) - Polynomial.X * Polynomial.C I
    let Q : Polynomial ℂ := Polynomial.C (a : ℂ) + Polynomial.X * Polynomial.C I
    have hq : ∀ t : ℝ, Q.eval (t : ℂ) ≠ 0 := by simpa [Q, mul_comm I] using hn
    simpa [step, ha, P, Q, mul_comm I] using
      (show Nonempty (RayControl p _) from ⟨RayControl.additive hu hb d P Q hq⟩)
  · have hc : (a : ℂ) - u x * I = conj ((a : ℂ) + u x * I) := by simp [sub_eq_add_neg]
    change ‖step a (u x + 0 * d)‖ = 1
    rw [step, ite_eq_right ha, zero_mul, add_zero, hc, norm_div, norm_conj,
      div_self (norm_ne_zero_iff.mpr (hn (u x)))]

theorem shifted_control {a : ℝ} {n : ℕ} (h : 0 < a + n) :
    PhaseRay p (fun x t => shifted a n (u x + t * d)) := by
  induction n generalizing a with
  | zero => exact PhaseRay.gamma (by simpa using h) hu hb d
  | succ n ih =>
    push_cast at h
    exact (step_control hu hb d a).mul (ih (a := a + 1) (by linarith))

theorem control (a : ℝ) : PhaseRay p (fun x t => regular a (u x + t * d)) :=
  shifted_control hu hb d (exists_shift a).choose_spec

end

theorem norm_regular (a x : ℝ) : ‖regular a x‖ = 1 := by
  have h := control (u := fun _ : Unit => x) measurable_const
    (PolynomialBound.const (fun _ => (0 : ℝ)) x) 1 a
  simpa using h.2 ()

theorem analytic_regular (a x : ℝ) : AnalyticAt ℝ (regular a) x := by
  have h := control (u := fun _ : Unit => x) measurable_const
    (PolynomialBound.const (fun _ => (0 : ℝ)) x) 1 a
  have ht : AnalyticAt ℝ (fun y => y - x) x := analyticAt_id.sub analyticAt_const
  have hc := (h.1.some.toRayDisks.analyticAt ()).comp_of_eq ht (sub_self x)
  simpa [Function.comp_def] using hc

end Langlands.TraceFormula.Ordinary.gammaPhase
