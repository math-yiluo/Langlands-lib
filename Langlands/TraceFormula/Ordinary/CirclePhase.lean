import Langlands.TraceFormula.Ordinary.ScalarPhase
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Rational normalizing factors on the unit circle -/

noncomputable section

set_option autoImplicit false

open Complex
open scoped ComplexConjugate

namespace Langlands.TraceFormula.Ordinary

/-- Imaginary twist in a multiplicative coordinate of frequency `c`. -/
def circleTwist (c v : ℝ) : ℂ := exp (v * (c * I))

theorem circleTwist.norm (c v : ℝ) : ‖circleTwist c v‖ = 1 := by
  simp [circleTwist, norm_exp]

theorem circleTwist.analyticAt (c v : ℝ) : AnalyticAt ℝ (circleTwist c) v :=
  (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp
    ((ofRealCLM.analyticAt v).mul analyticAt_const)

/-- Evaluation of a reduced rational function along the imaginary twist. -/
def circleFactor (r : RatFunc ℂ) (c v : ℝ) : ℂ :=
  r.num.eval (circleTwist c v) / r.denom.eval (circleTwist c v)

namespace ScalarPhase

open _root_.Polynomial in
private theorem linear_extension (b : ℂ) :
    ∃ P Q : Polynomial ℂ, ∀ z : ℂ, ‖z‖ = 1 → Q.eval z ≠ 0 ∧
      ‖P.eval z / Q.eval z‖ = 1 ∧
      (z - b ≠ 0 → conj (z - b) / (z - b) = P.eval z / Q.eval z) := by
  by_cases hb : ‖b‖ = 1
  · refine ⟨C (-conj b), X, fun z hz => ?_⟩
    have hz' : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
    have hb' : b ≠ 0 := norm_ne_zero_iff.mp (by rw [hb]; exact one_ne_zero)
    simp only [eval_C, eval_X]
    refine ⟨hz', by simp [hz, hb], fun h => ?_⟩
    rw [map_sub, ← inv_eq_conj hz, ← inv_eq_conj hb]
    field_simp
    ring
  · refine ⟨1 - C (conj b) * X, X * (X - C b), fun z hz => ?_⟩
    have hz' : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
    have hn : z - b ≠ 0 := sub_ne_zero.mpr (fun e => hb (e ▸ hz))
    have he : conj (z - b) / (z - b) = (1 - conj b * z) / (z * (z - b)) := by
      rw [map_sub, ← inv_eq_conj hz]
      field_simp
    simp only [eval_C, eval_X, eval_mul, eval_sub, eval_one]
    refine ⟨mul_ne_zero hz' hn, ?_, fun _ => he⟩
    rw [← he, norm_div, norm_conj, div_self (norm_ne_zero_iff.mpr hn)]

variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y] {u : X → ℝ}

theorem circleLinear (p : X → Y) (hu : Measurable u) (c : ℝ) (b : ℂ) :
    ScalarPhase p u (fun v => circleTwist c v - b) := by
  obtain ⟨P, Q, h⟩ := linear_extension b
  let g := fun v => P.eval (circleTwist c v) / Q.eval (circleTwist c v)
  refine ⟨g, fun d => ⟨?_, fun x => (h _ (circleTwist.norm _ _)).2.1⟩, fun v hv =>
    ⟨(circleTwist.analyticAt c v).sub analyticAt_const, (h _ (circleTwist.norm _ _)).2.2 hv⟩⟩
  have hm : Measurable (fun x => circleTwist c (u x)) := by unfold circleTwist; fun_prop
  have he (x : X) (t : ℝ) : circleTwist c (u x + t * d) =
      circleTwist c (u x) * exp (t * (d * (c * I))) := by
    simp only [circleTwist, ofReal_add, ofReal_mul, add_mul, mul_assoc, exp_add]
  simp only [g, he]
  exact ⟨RayControl.multiplicative p hm (fun x => circleTwist.norm _ _)
    (d * (c * I)) P Q (fun z hz => (h z hz).1)⟩

theorem circlePolynomial (p : X → Y) (hu : Measurable u) (c : ℝ) (P : Polynomial ℂ) :
    ScalarPhase p u (fun v => P.eval (circleTwist c v)) := by
  simp only [(IsAlgClosed.splits P).eval_eq_prod_roots]
  apply (const p u P.leadingCoeff).mul
  induction P.roots using Multiset.induction_on with
  | empty => simpa using const p u 1
  | cons b s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (circleLinear p hu c b).mul ih

theorem circle (p : X → Y) (hu : Measurable u) (c : ℝ) (r : RatFunc ℂ) :
    ScalarPhase p u (circleFactor r c) :=
  (circlePolynomial p hu c r.num).div (circlePolynomial p hu c r.denom)

end ScalarPhase
end Langlands.TraceFormula.Ordinary
