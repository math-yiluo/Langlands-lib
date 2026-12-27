import Langlands.LinearAlgebra.GMFamilySmoothDivision

/-! # Interpolation for families of eigenmaps -/

noncomputable section

open Filter Set Langlands.GMFamily
open scoped ContDiff Topology

universe u v w r q

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

/-- Interpolate prescribed rows at every parameter, given a smooth projection
modulo the common kernel, linear denominators and local lifts for coincident
rows at a dense set of points of each wall. -/
def WeylInterpolationStatement : Prop :=
  ∀ (V : Type u) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    (ι : Type w) [Fintype ι] [DecidableEq ι]
    (Y : ι → Type r) [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℂ (Y i)]
    (κ : Type q) (s : Finset κ) (l : κ → V →L[ℝ] ℝ),
    (∀ k ∈ s, l k ≠ 0) →
    ∀ (U : Set V), IsOpen U →
    ∀ (T P : V → X →L[ℂ] X) (μ : ι → V → ℂ) (F : (i : ι) → V → X →L[ℂ] Y i)
      (x : ι → V → X),
    ContDiffOn ℝ ∞ (fun t => (T t).restrictScalars ℝ) U →
    ContDiffOn ℝ ∞ (fun t => (P t).restrictScalars ℝ) U →
    (∀ i, ContDiffOn ℝ ∞ (μ i) U) → (∀ i, ContinuousOn (F i) U) →
    (∀ i, ContDiffOn ℝ ∞ (x i) U) →
    (∀ t ∈ U, ∀ i a, F i t (T t a) = μ i t • F i t a) →
    (∀ t ∈ U, ∀ i a, F i t (P t a) = F i t a) →
    (∀ t ∈ U, (∀ k ∈ s, l k t ≠ 0) → ∀ a b,
      (∀ i, F i t a = F i t b) → P t a = P t b) →
    (∀ i, ∃ c : V → ℂ, ContDiffOn ℝ ∞ c U ∧ ∀ t ∈ U,
      imaginaryProduct s l t = c t * ∏ j ∈ Finset.univ.erase i, (μ i t - μ j t)) →
    (∀ k ∈ s, ∀ p ∈ U, l k p = 0 → p ∈ closure
      {t | t ∈ U ∧ l k t = 0 ∧ ∀ i, ∃ y : V → X, ContinuousAt y t ∧
        ∀ᶠ a in 𝓝 t, ∀ j, μ j t = μ i t → F j a (y a) = F j a (x j a)}) →
    ∀ p ∈ U, ∃ y : X, ∀ i, F i p y = F i p (x i p)

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
