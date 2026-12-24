import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-! # A common unitary normalization for cleared operator families -/

noncomputable section
open scoped ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v w t

/-- The positive scale with square equal to the absolute value of `s`. -/
def polarScale (s : ℂ) : ℂ := (s * conj s) ^ ((1 / 4 : ℝ) : ℂ)

/-- Quotient of the opposite normalizing factors after cancelling the common pole. -/
def polarPhase (s : ℂ) : ℂ := s / polarScale s ^ 2

/-- Forward and reverse normalization by functions of the same residual scalar,
with strong continuity and real analytic dependence along analytic parameters. -/
def BalancedUnitary {X : Type u} [TopologicalSpace X]
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {W : Type w} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (σ : X → ℂ) (A : X → V →ₗ[ℂ] W) (B : X → W →ₗ[ℂ] V)
    (U : X → V ≃ₗᵢ[ℂ] W) : Prop :=
  (∀ x, σ x ≠ 0 ∧ ‖polarPhase (σ x)‖ = 1 ∧
    (U x).toLinearIsometry.toLinearMap = polarScale (σ x) • A x ∧
    (U x).symm.toLinearIsometry.toLinearMap = (σ x / polarScale (σ x)) • B x) ∧
  (∀ v, Continuous fun x => U x v) ∧ (∀ w, Continuous fun x => (U x).symm w) ∧
  ∀ {E : Type t} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → X) (y : E),
    AnalyticAt ℝ (fun z => σ (f z)) y →
    (∀ v, AnalyticAt ℝ (fun z => A (f z) v) y) →
    (∀ w, AnalyticAt ℝ (fun z => B (f z) w) y) →
    AnalyticAt ℝ (fun z => polarPhase (σ (f z))) y ∧
      (∀ v, AnalyticAt ℝ (fun z => U (f z) v) y) ∧
      (∀ w, AnalyticAt ℝ (fun z => (U (f z)).symm w) y)

/-- On a nonzero source the cleared norm and composition identities on a
dense set determine one unitary normalization throughout the parameter space. -/
def BalancedUnitaryStatement : Prop :=
  ∀ {X : Type u} [TopologicalSpace X]
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V] [Nontrivial V]
    {W : Type w} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (σ : X → ℂ) (A : X → V →ₗ[ℂ] W) (B : X → W →ₗ[ℂ] V),
    Continuous σ → (∀ v, Continuous fun x => A x v) → (∀ w, Continuous fun x => B x w) →
    ∀ D : Set X, Dense D →
    (∀ x ∈ D, ∀ v, ‖σ x‖ * ‖A x v‖ ^ 2 = ‖v‖ ^ 2) →
    (∀ x ∈ D, ∀ w, σ x • A x (B x w) = w) →
    ∃! U : X → V ≃ₗᵢ[ℂ] W, BalancedUnitary.{u,v,w,t} σ A B U

end Langlands.TraceFormula.Ordinary.WeightedCharacter
