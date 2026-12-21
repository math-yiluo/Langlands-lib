import Langlands.TraceFormula.Ordinary.WeightedCharacter.AxisContinuation
import Langlands.Analysis.OperatorTrace

/-! # Traces of shifted unitary intertwiners in a fixed Hilbert picture -/

noncomputable section
open Filter Langlands.GMFamily Langlands.Analysis.OperatorIdeals
open scoped Topology

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter

universe u v w

namespace TraceChambers

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)] [∀ S, InnerProductSpace ℂ (K S)]
    (N : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S) (I : StrongDual ℝ a → H →L[ℂ] H)

/-- The transition between adjacent pictures depends only on the simple root coordinate. -/
def RankOneTransitions : Prop :=
  ∀ S ∈ parabolics R a, ∀ S' ∈ parabolics R a, ∀ v : a, IsAdjacentAlong R a S S' v →
    ∀ x y : StrongDual ℝ a, x v = y v →
      (N S' x).symm.trans (N S x) = (N S' y).symm.trans (N S y)

/-- The operator ratio based at `x` with displacement `Λ`. -/
def shift (x : StrongDual ℝ a) (S : Finset E) (Λ : StrongDual ℝ a) : H →L[ℂ] H :=
  (N S x).symm.toLinearIsometry.toContinuousLinearMap.comp
    (N S (x + Λ)).toLinearIsometry.toContinuousLinearMap

/-- The scalar chamber function for the integrated test operator `I`. -/
def traced (x : StrongDual ℝ a) (S : Finset E) (Λ : StrongDual ℝ a) : ℂ :=
  operatorTrace ((shift a N x S Λ).comp (I x))

/-- A local trace-class factorization of the test with analytic dependence of the
shift between the outer factors, in operator norm. -/
def AnalyticFactorization : Prop :=
  ∀ x : StrongDual ℝ a, ∃ (B : H →L[ℂ] H) (A C : StrongDual ℝ a → H →L[ℂ] H),
    IsTraceClass B ∧ (∀ᶠ y in 𝓝 x, I y = ((A y).comp B).comp (C y)) ∧
    ∀ S ∈ parabolics R a, AnalyticAt ℝ (fun p : StrongDual ℝ a × StrongDual ℝ a =>
      (C p.1).comp ((shift a N p.1 S p.2).comp (A p.1))) (x, 0)

end TraceChambers

open TraceChambers

/-- Analyticity and existence of the weighted trace of normalized shifts. -/
def TraceChambersStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)] [∀ S, InnerProductSpace ℂ (K S)]
    (N : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S) (I : StrongDual ℝ a → H →L[ℂ] H),
    RankOneTransitions R a N → AnalyticFactorization R a N I →
      (∀ x, IsTraceClass (I x)) ∧
      (∀ x S Λ, IsTraceClass ((shift a N x S Λ).comp (I x))) ∧
      (∀ x S, traced a N I x S 0 = operatorTrace (I x)) ∧
      AnalyticChambers R a (traced a N I) ∧
      (∀ x, HasWeight R a (traced a N I x) (weight R a (traced a N I x))) ∧
      AnalyticOnNhd ℝ (fun x => weight R a (traced a N I x)) Set.univ ∧
      (a = centralSpace R → ∀ x, weight R a (traced a N I x) = operatorTrace (I x))

end Langlands.TraceFormula.Ordinary.WeightedCharacter
