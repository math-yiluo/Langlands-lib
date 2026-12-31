import Langlands.TraceFormula.Ordinary.RayInverse
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Rational functions in additive and multiplicative twist coordinates -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Filter Metric
open scoped Topology

namespace Langlands.TraceFormula.Ordinary.RayControl

variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
  {p : X → Y} {f : X → ℝ → ℂ}

/-- Allow the constant term along the ray to vary with the twist. -/
def base {u : X → ℂ} (hu : Measurable u) (hb : PolynomialBound p u) :
    RayControl p (fun x _ => u x) where
  radius _ := 1
  pos _ := one_pos
  inverse := PolynomialBound.const _ _
  extension x _ := u x
  germ _ := EventuallyEq.rfl
  analytic _ := analyticOnNhd_const
  bound x := ‖u x‖
  growth := hb.mono (by simp)
  estimate _ _ _ := le_rfl
  value _ := u
  measurable _ := hu
  agrees _ := EventuallyEq.rfl

def linear (p : X → Y) (c : ℂ) : RayControl p (fun _ t => (t : ℂ) * c) where
  radius _ := 1
  pos _ := one_pos
  inverse := PolynomialBound.const _ _
  extension _ z := z * c
  germ _ := EventuallyEq.rfl
  analytic _ _ _ := analyticAt_id.mul analyticAt_const
  bound _ := ‖c‖
  growth := PolynomialBound.const _ _
  estimate _ z hz := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using hz)
  value t _ := (t : ℂ) * c
  measurable _ := measurable_const
  agrees _ := EventuallyEq.rfl

def exponential (p : X → Y) (c : ℂ) :
    RayControl p (fun _ t => Complex.exp ((t : ℂ) * c)) where
  radius _ := 1
  pos _ := one_pos
  inverse := PolynomialBound.const _ _
  extension _ z := Complex.exp (z * c)
  germ _ := EventuallyEq.rfl
  analytic _ _ _ := (analyticAt_id.mul analyticAt_const).cexp'
  bound _ := Real.exp ‖c‖
  growth := PolynomialBound.const _ _
  estimate x z hz := (Complex.norm_exp_le_exp_norm _).trans
    (Real.exp_le_exp.mpr ((linear p c).estimate x z hz))
  value t _ := Complex.exp ((t : ℂ) * c)
  measurable _ := measurable_const
  agrees _ := EventuallyEq.rfl

variable (D : RayControl p f)

include D in
theorem pow (n : ℕ) : Nonempty (RayControl p (fun x t => f x t ^ n)) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact ⟨const p 1⟩
  | succ n ih =>
    simp only [pow_succ]
    exact ⟨ih.some.mul D⟩

include D in
theorem eval (P : Polynomial ℂ) :
    Nonempty (RayControl p (fun x t => P.eval (f x t))) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    simp only [Polynomial.eval_add]
    exact ⟨hp.some.add hq.some⟩
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact ⟨(const p a).mul (D.pow n).some⟩

omit [MeasurableSpace X] in
/-- The image of a closed set under complex polynomial evaluation is closed.
Separation from zero gives one lower bound at all the centers. -/
theorem reciprocal_bound (p : X → Y) {s : Set ℂ} (hs : IsClosed s) {u : X → ℂ}
    (hu : ∀ x, u x ∈ s) {Q : Polynomial ℂ} (hq : ∀ z ∈ s, Q.eval z ≠ 0) :
    PolynomialBound p (fun x => (Q.eval (u x))⁻¹) := by
  have hz : (0 : ℂ) ∈ (Q.eval '' s)ᶜ := by
    rintro ⟨z, h, he⟩
    exact hq z h he
  obtain ⟨ε, hε, hball⟩ := isOpen_iff.mp (Q.isClosedMap_eval s hs).isOpen_compl 0 hz
  refine ⟨0, ε⁻¹, fun x => ?_⟩
  rw [pow_zero, mul_one, norm_inv]
  apply inv_anti₀ hε
  by_contra! h
  exact hball (show Q.eval (u x) ∈ ball 0 ε from by simpa using h) ⟨u x, hu x, rfl⟩

def rational (P Q : Polynomial ℂ) {s : Set ℂ} (hs : IsClosed s)
    (hf : ∀ x, f x 0 ∈ s) (hq : ∀ z ∈ s, Q.eval z ≠ 0) :
    RayControl p (fun x t => P.eval (f x t) / Q.eval (f x t)) :=
  (D.eval P).some.div (D.eval Q).some (fun x => hq _ (hf x)) (reciprocal_bound p hs hf hq)

def additive {u : X → ℝ} (hu : Measurable u) (hb : PolynomialBound p u)
    (d : ℝ) (P Q : Polynomial ℂ) (hq : ∀ t : ℝ, Q.eval (t : ℂ) ≠ 0) :
    RayControl p (fun x t => P.eval ((u x : ℂ) + (t : ℂ) * d) /
      Q.eval ((u x : ℂ) + (t : ℂ) * d)) := by
  let A : RayControl p (fun x _ => (u x : ℂ)) :=
    base (Complex.continuous_ofReal.measurable.comp hu) (hb.mono (by simp))
  refine (A.add (linear p d)).rational P Q
    (s := {z : ℂ | z.im = 0}) (isClosed_eq Complex.continuous_im continuous_const) ?_ ?_
  · intro x
    simp
  · intro z hz
    have hi : z.im = 0 := hz
    have he : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hi]
    rw [he]
    exact hq z.re

def multiplicative (p : X → Y) {u : X → ℂ} (hu : Measurable u) (hb : ∀ x, ‖u x‖ = 1)
    (c : ℂ) (P Q : Polynomial ℂ) (hq : ∀ z : ℂ, ‖z‖ = 1 → Q.eval z ≠ 0) :
    RayControl p (fun x t => P.eval (u x * Complex.exp (t * c)) /
      Q.eval (u x * Complex.exp (t * c))) := by
  have h : PolynomialBound p u := ⟨0, 1, by simp [hb]⟩
  exact ((base hu h).mul (exponential p c)).rational P Q
    (s := {z : ℂ | ‖z‖ = 1}) (isClosed_eq continuous_norm continuous_const)
    (fun x => by simp [hb]) hq

end Langlands.TraceFormula.Ordinary.RayControl
