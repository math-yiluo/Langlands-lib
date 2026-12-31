import Langlands.TraceFormula.Ordinary.RayControl
import Mathlib.Analysis.Complex.Schwarz

/-! # Inverting a ray germ from estimates at the center -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open Filter Metric
open scoped Topology

namespace Langlands.TraceFormula.Ordinary.RayControl

variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
  {p : X → Y} {f g : X → ℝ → ℂ} (A : RayControl p f)

theorem center (x : X) : A.extension x 0 = f x 0 := by
  simpa using (A.germ x).eq_of_nhds.symm

theorem center_le (x : X) : ‖f x 0‖ ≤ A.bound x := by
  rw [← A.center]
  exact A.estimate x 0 (mem_closedBall_self (A.pos x).le)

/-- A smaller disk for a denominator with nonzero center value. -/
def inverseRadius (x : X) : ℝ :=
  A.radius x * ‖f x 0‖ / (4 * A.bound x)

theorem inverseRadius_pos (x : X) (h : f x 0 ≠ 0) : 0 < A.inverseRadius x := by
  have h₀ := norm_pos_iff.mpr h
  exact div_pos (mul_pos (A.pos x) h₀) (mul_pos (by norm_num) (h₀.trans_le (A.center_le x)))

theorem inverseRadius_lt (x : X) (h : f x 0 ≠ 0) : A.inverseRadius x < A.radius x := by
  have h₀ := norm_pos_iff.mpr h
  have hb := h₀.trans_le (A.center_le x)
  apply (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hb)).mpr
  exact mul_lt_mul_of_pos_left (by linarith [A.center_le x]) (A.pos x)

theorem inverseRadius_growth (hb : PolynomialBound p (fun x => (f x 0)⁻¹)) :
    PolynomialBound p (fun x => (A.inverseRadius x)⁻¹) := by
  have hn : PolynomialBound p (fun x => ‖f x 0‖⁻¹) := by
    apply hb.mono
    simp
  apply (((PolynomialBound.const p (4 : ℝ)).mul A.growth).mul (hn.mul A.inverse)).mono
  intro x
  simp only [inverseRadius, div_eq_mul_inv, mul_inv_rev, inv_inv, le_refl]

/-- The denominator loses at most half its center norm on the smaller disk. -/
theorem lower (x : X) (h : f x 0 ≠ 0) {z : ℂ} (hz : z ∈ closedBall 0 (A.inverseRadius x)) :
    ‖f x 0‖ / 2 ≤ ‖A.extension x z‖ := by
  have hb := (norm_pos_iff.mpr h).trans_le (A.center_le x)
  have hr := A.pos x
  have hd : DifferentiableOn ℂ (A.extension x) (ball 0 (A.radius x)) :=
    fun w hw => (A.analytic x w (ball_subset_closedBall hw)).differentiableAt.differentiableWithinAt
  have hm : Set.MapsTo (A.extension x) (ball 0 (A.radius x))
      (closedBall (A.extension x 0) (2 * A.bound x)) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm, A.center, two_mul]
    exact (norm_sub_le _ _).trans
      (add_le_add (A.estimate x w (ball_subset_closedBall hw)) (A.center_le x))
  have hs := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm
    (closedBall_subset_ball (A.inverseRadius_lt x h) hz)
  have he : dist (A.extension x z) (A.extension x 0) ≤ ‖f x 0‖ / 2 := calc
    _ ≤ 2 * A.bound x / A.radius x * A.inverseRadius x :=
      hs.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) (by positivity))
    _ = _ := by
      unfold inverseRadius
      field_simp
      norm_num
  rw [A.center, dist_eq_norm] at he
  have hn := norm_le_norm_sub_add (f x 0) (A.extension x z)
  rw [norm_sub_rev] at hn
  linarith

/-- Inversion needs a polynomial bound for the reciprocal at the center
only. Nonvanishing on the smaller disk follows by Schwarz's lemma. -/
def inv (h : ∀ x, f x 0 ≠ 0) (hb : PolynomialBound p (fun x => (f x 0)⁻¹)) :
    RayControl p (fun x t => (f x t)⁻¹) where
  radius := A.inverseRadius
  pos x := A.inverseRadius_pos x (h x)
  inverse := A.inverseRadius_growth hb
  extension x z := (A.extension x z)⁻¹
  germ x := (A.germ x).inv
  analytic x z hz := by
    have he := (half_pos (norm_pos_iff.mpr (h x))).trans_le (A.lower x (h x) hz)
    exact (A.analytic x z (closedBall_subset_closedBall (A.inverseRadius_lt x (h x)).le hz)).inv
      (norm_pos_iff.mp he)
  bound x := 2 * ‖(f x 0)⁻¹‖
  growth := (PolynomialBound.const p (2 : ℝ)).mul (hb.mono (by simp))
  estimate x z hz := by
    rw [norm_inv, norm_inv, ← div_eq_mul_inv, ← inv_div]
    exact inv_anti₀ (half_pos (norm_pos_iff.mpr (h x))) (A.lower x (h x) hz)
  value t x := (A.value t x)⁻¹
  measurable t := (A.measurable t).inv
  agrees x := (A.agrees x).inv

def div (B : RayControl p g) (h : ∀ x, g x 0 ≠ 0)
    (hb : PolynomialBound p (fun x => (g x 0)⁻¹)) :
    RayControl p (fun x t => f x t / g x t) := by
  simp_rw [div_eq_mul_inv]
  exact A.mul (B.inv h hb)

end Langlands.TraceFormula.Ordinary.RayControl
