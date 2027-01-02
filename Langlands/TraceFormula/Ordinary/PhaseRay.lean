import Langlands.TraceFormula.Ordinary.GammaPhase
import Langlands.TraceFormula.Ordinary.UnitaryBlock

/-! # Scalar phases along imaginary twists -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

open Metric Filter
open scoped Topology

namespace Langlands.TraceFormula.Ordinary

variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y] {p : X → Y}

/-- A controlled scalar germ with a unit-modulus value at each center. -/
def PhaseRay (p : X → Y) (f : X → ℝ → ℂ) : Prop :=
  Nonempty (RayControl p f) ∧ ∀ x, ‖f x 0‖ = 1

namespace PhaseRay

variable {f g : X → ℝ → ℂ}

theorem const (p : X → Y) {c : ℂ} (hc : ‖c‖ = 1) : PhaseRay p (fun _ _ => c) :=
  ⟨⟨RayControl.const p c⟩, fun _ => hc⟩

theorem mul (hf : PhaseRay p f) (hg : PhaseRay p g) :
    PhaseRay p (fun x t => f x t * g x t) :=
  ⟨⟨hf.1.some.mul hg.1.some⟩, by simp [hf.2, hg.2]⟩

theorem inv (hf : PhaseRay p f) : PhaseRay p (fun x t => (f x t)⁻¹) := by
  have h₀ : ∀ x, f x 0 ≠ 0 := fun x => norm_pos_iff.mp (by rw [hf.2]; exact one_pos)
  have hb : PolynomialBound p (fun x => (f x 0)⁻¹) := ⟨0, 1, by simp [hf.2]⟩
  exact ⟨⟨hf.1.some.inv h₀ hb⟩, by simp [hf.2]⟩

theorem div (hf : PhaseRay p f) (hg : PhaseRay p g) :
    PhaseRay p (fun x t => f x t / g x t) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

theorem prod {ι : Type*} (s : Finset ι) (a : ι → X → ℝ → ℂ)
    (h : ∀ i ∈ s, PhaseRay p (a i)) :
    PhaseRay p (fun x t => ∏ i ∈ s, a i x t) := by
  refine ⟨RayControl.prod s a (fun i hi => (h i hi).1), fun x => ?_⟩
  rw [norm_prod]
  exact Finset.prod_eq_one fun i hi => (h i hi).2 x

theorem det {ι : Type*} [Fintype ι] [DecidableEq ι] {A : X → ℝ → Matrix ι ι ℂ}
    (ha : UnitaryBlock p A) : PhaseRay p (fun x t => (A x t).det) := ha.det

theorem relative (hf : PhaseRay p f) :
    PhaseRay p (fun x t => (f x 0)⁻¹ * f x t) :=
  (show PhaseRay p (fun x _ => f x 0) from ⟨⟨hf.1.some.freeze⟩, hf.2⟩).inv.mul hf

theorem gamma {a : ℝ} (ha : 0 < a) {u : X → ℝ} (hu : Measurable u)
    (hb : PolynomialBound p u) (d : ℝ) :
    PhaseRay p (fun x t => gammaPhase a ((u x + t * d : ℝ) : ℂ)) := by
  obtain ⟨δ, C, hδ, hC, h⟩ := gammaPhase.strip ha
  let r := δ / (1 + ‖d‖)
  have hr : 0 < r := by unfold r; positivity
  have hd (z : ℂ) (hz : z ∈ closedBall 0 r) : ‖z * (d : ℂ)‖ ≤ δ := by
    have hz' : ‖z‖ ≤ r := by simpa using hz
    rw [norm_mul, Complex.norm_real]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (norm_nonneg z)).trans ((le_div_iff₀ (by positivity : 0 < 1 + ‖d‖)).mp hz')
  have hm (x : X) (z : ℂ) (hz : z ∈ closedBall 0 r) :
      |((u x : ℂ) + z * (d : ℂ)).im| ≤ δ := by
    rw [Complex.add_im, Complex.ofReal_im, zero_add]
    exact (Complex.abs_im_le_norm _).trans (hd z hz)
  have hc : Continuous (fun x : ℝ => gammaPhase a x) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (gammaPhase.analytic (z := x) (by simpa using ha)).continuousAt.comp
      Complex.continuous_ofReal.continuousAt
  have hn : PolynomialBound p (fun x => ‖u x‖) := hb.mono (by simp)
  refine ⟨⟨{
    radius := fun _ => r
    pos := fun _ => hr
    inverse := PolynomialBound.const p _
    extension := fun x z => gammaPhase a ((u x : ℂ) + z * (d : ℂ))
    germ := fun x => Eventually.of_forall fun t => by simp
    analytic := ?_
    bound := fun x => C * (a + (‖u x‖ + δ))
    growth := (PolynomialBound.const p C).mul
      ((PolynomialBound.const p a).add (hn.add (PolynomialBound.const p δ)))
    estimate := ?_
    value := fun t x => gammaPhase a ((u x + t * d : ℝ) : ℂ)
    measurable := fun t => hc.measurable.comp (hu.add measurable_const)
    agrees := fun _ => EventuallyEq.rfl
  }⟩, fun x => gammaPhase.norm_real ha _⟩
  · intro x z hz
    exact (h _ (hm x z hz)).1.comp_of_eq
      (show AnalyticAt ℂ (fun w => (u x : ℂ) + w * (d : ℂ)) z from
        analyticAt_const.add (analyticAt_id.mul analyticAt_const)) rfl
  · intro x z hz
    refine (h _ (hm x z hz)).2.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hC)
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real]
    exact add_le_add_right (hd z hz) _

end PhaseRay
end Langlands.TraceFormula.Ordinary
