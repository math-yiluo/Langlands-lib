import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Uniform unit-interval variation of local normalized coefficients -/

noncomputable section
set_option autoImplicit false
open MeasureTheory

namespace Langlands.TraceFormula.TwistedDiscrete

namespace Adjacent

/-- The argument of a rational local matrix coefficient. -/
inductive Parameter where
  | line
  | circle (q : ℝ) (hq : 1 < q)

/-- Complex coordinate at infinity or its exponentiation at a finite place. -/
def Parameter.arg : Parameter → ℂ → ℂ
  | .line, s => s
  | .circle q _, s => Complex.exp (s * (Real.log q : ℂ))

/-- A scalar entry after cancellation of removable poles on the unitary axis. -/
structure Entry (w : Parameter) where
  P : Polynomial ℂ
  Q : Polynomial ℂ
  regular : ∀ t : ℝ, Q.eval (w.arg (t * Complex.I)) ≠ 0
  bounded : ∀ t : ℝ, ‖P.eval (w.arg (t * Complex.I)) / Q.eval (w.arg (t * Complex.I))‖ ≤ 1

variable {w : Parameter}

/-- Degree bound for the displayed presentation, without requiring coprimality. -/
def Entry.degree (f : Entry w) : ℕ := max f.P.natDegree f.Q.natDegree

/-- The local coefficient in the common coroot coordinate. -/
def Entry.value (f : Entry w) (s : ℂ) : ℂ := f.P.eval (w.arg s) / f.Q.eval (w.arg s)

/-- The norm includes the derivative of the change of variable at a finite place. -/
def Entry.speed (f : Entry w) (t : ℝ) : ℝ := ‖deriv f.value (t * Complex.I)‖

end Adjacent

/-- Uniform variation for fixed local parameter, independent of the coefficients
and the position of the interval. -/
def AdjacentVariationStatement : Prop :=
  ∀ w : Adjacent.Parameter, ∃ C : ℝ, 0 < C ∧ ∀ f : Adjacent.Entry w,
    (∀ t : ℝ, AnalyticAt ℂ f.value (t * Complex.I)) ∧ ∀ k : ℤ,
    IntegrableOn f.speed (Set.Ico (k : ℝ) (k + 1)) ∧
    (∫ t in Set.Ico (k : ℝ) (k + 1), f.speed t) ≤ C * f.degree

end Langlands.TraceFormula.TwistedDiscrete
