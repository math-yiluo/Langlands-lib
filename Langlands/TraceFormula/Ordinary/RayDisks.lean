import Langlands.TraceFormula.Ordinary.SectionGrowth
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Cauchy estimates on disks of varying radii for chamber entries -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

open Filter Metric
open scoped Topology

namespace Langlands.TraceFormula.Ordinary

variable {X Y : Type*} [NormedAddCommGroup Y] {p : X → Y}

namespace PolynomialBound

theorem mul {𝕜 : Type*} [NormedField 𝕜] {a b : X → 𝕜}
    (ha : PolynomialBound p a) (hb : PolynomialBound p b) :
    PolynomialBound p (fun x => a x * b x) := by
  obtain ⟨d,c,hc⟩ := ha
  obtain ⟨e,r,hr⟩ := hb
  refine ⟨d + e, c * r, fun x => ?_⟩
  rw [norm_mul, pow_add, mul_mul_mul_comm c]
  exact mul_le_mul (hc x) (hr x) (norm_nonneg _) ((norm_nonneg _).trans (hc x))

theorem const {E : Type*} [NormedAddCommGroup E] (p : X → Y) (a : E) :
    PolynomialBound p (fun _ => a) :=
  ⟨0, ‖a‖, by simp⟩

theorem pow {𝕜 : Type*} [NormedField 𝕜] {a : X → 𝕜} (ha : PolynomialBound p a) (n : ℕ) :
    PolynomialBound p (fun x => a x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using const p (1 : 𝕜)
  | succ n ih => simpa only [pow_succ] using ih.mul ha

theorem mono {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {a : X → E} {b : X → F} (hb : PolynomialBound p b) (h : ∀ x, ‖a x‖ ≤ ‖b x‖) :
    PolynomialBound p a := by
  obtain ⟨d,c,hc⟩ := hb
  exact ⟨d,c,fun x => (h x).trans (hc x)⟩

end PolynomialBound

/-- Extensions of real ray germs to complex disks, with polynomial control
of both the size and the inverse radius in the spectral parameter. -/
structure RayDisks (p : X → Y) (f : X → ℝ → ℂ) where
  radius : X → ℝ
  pos : ∀ x, 0 < radius x
  inverse : PolynomialBound p (fun x => (radius x)⁻¹)
  extension : X → ℂ → ℂ
  germ : ∀ x, f x =ᶠ[𝓝 0] fun t : ℝ => extension x t
  analytic : ∀ x, AnalyticOnNhd ℂ (extension x) (closedBall 0 (radius x))
  bound : X → ℝ
  growth : PolynomialBound p bound
  estimate : ∀ x, ∀ z ∈ closedBall 0 (radius x), ‖extension x z‖ ≤ bound x

namespace RayDisks

variable {f : X → ℝ → ℂ} (D : RayDisks p f)

theorem analytic_center (x : X) : AnalyticAt ℂ (D.extension x) 0 :=
  D.analytic x 0 (mem_closedBall_self (D.pos x).le)

include D in
theorem analyticAt (x : X) : AnalyticAt ℝ (f x) 0 := by
  rw [analyticAt_congr (D.germ x)]
  have h : AnalyticAt ℂ (D.extension x) ((0 : ℝ) : ℂ) := by
    simpa using D.analytic_center x
  exact (h.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt _)

theorem iteratedDeriv_real {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ => g t) 0 = iteratedDeriv n g 0 := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ', ← ih hg.deriv]
    apply EventuallyEq.iteratedDeriv_eq
    have h : Tendsto Complex.ofReal (𝓝 0) (𝓝 0) := by
      simpa using Complex.continuous_ofReal.tendsto 0
    filter_upwards [h.eventually hg.eventually_analyticAt] with t ht
    exact (ht.differentiableAt.hasDerivAt.comp_ofReal (z := t)).deriv

include D in
theorem derivative_bound (n : ℕ) : PolynomialBound p (fun x => iteratedDeriv n (f x) 0) := by
  apply (((PolynomialBound.const p (n.factorial : ℝ)).mul D.growth).mul
    (D.inverse.pow n)).mono
  intro x
  rw [(D.germ x).iteratedDeriv_eq n, iteratedDeriv_real (D.analytic_center x)]
  have h : DiffContOnCl ℂ (D.extension x) (ball 0 (D.radius x)) :=
    (D.analytic x).differentiableOn.diffContOnCl_ball (Set.Subset.refl _)
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (D.pos x) h
    (fun z hz => D.estimate x z (sphere_subset_closedBall hz))).trans ?_
  rw [div_eq_mul_inv, inv_pow, Real.norm_eq_abs]
  exact le_abs_self _

end RayDisks
end Langlands.TraceFormula.Ordinary
