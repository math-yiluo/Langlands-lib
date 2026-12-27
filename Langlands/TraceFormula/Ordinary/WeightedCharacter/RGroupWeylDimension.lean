import Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroupQuotient
import Langlands.LinearAlgebra.GMFamilySmoothDivision
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! # Dimension of the span of a projective Weyl action by row selection -/

noncomputable section

open Langlands.GMFamily
open scoped ContDiff

universe u v w r s p q

namespace Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup

/-- It suffices to separate the scalar class from the other rows. The
projective multiplication law then separates every class. -/
def WeylDimensionStatement : Prop :=
  ∀ (W : Type u) [Group W] [Finite W] (E : Type v) [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Nontrivial E] (A : WeylAction W E)
    (Z : Type w) [AddCommGroup Z] [Module ℂ Z] (ev : E →ₗ[ℂ] Z)
    (V : Type r) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (X : Type s) [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
    (J : X →ₗ[ℂ] E) (ι : Type p) [Fintype ι] (tag : W → ι) (B : Set ι)
    (Y : ι → Type q) [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℂ (Y i)]
    [∀ i, FiniteDimensional ℂ (Y i)] (U : Set V), IsOpen U → (0 : V) ∈ U →
    ∀ (T : V → X →L[ℂ] X) (F : (i : ι) → V → X →L[ℂ] Y i)
      (a : ι → ℂ) (b : ι → V →L[ℝ] ℝ) (ρ : ℝ),
    let μ := fun i t => a i * Complex.exp (imaginaryFactor (b i) t)
    (∀ i, ‖a i‖ = 1) → (∀ i, ∃ v, ∀ j, i ≠ j → b j v < b i v) →
    ContDiffOn ℝ ∞ T U → (∀ i, ContinuousOn (F i) U) →
    (∀ t ∈ U, ∀ i x, F i t (T t x) = μ i t • F i t x) →
    (∀ t ∈ U, Function.Injective (fun i => μ i t) → ∀ i, Function.Surjective (F i t)) →
    ρ < 1 → (∀ t ∈ U, Function.Injective (fun i => μ i t) → ∀ z : ℂ, ∀ x : X,
      (∀ i, F i t x = 0) → x ≠ 0 → T t x = z • x → ‖z‖ ≤ ρ) →
    (∀ w, tag w ∈ B ↔ w ∈ A.scalarSubgroup) →
    (∀ w x, F (tag w) 0 x = 0 ↔ ev (A.op w (J x)) = 0) →
    (∃ x, ev (J x) ≠ 0) → (∀ i ∈ B, ∀ j ∉ B, Function.Surjective ((F i 0).prod (F j 0))) →
    (∃ x, ev (J x) ≠ 0 ∧ ∀ w ∉ A.scalarSubgroup, ev (A.op w (J x)) = 0) ∧
    (∀ t : A.Representatives, LinearIndependent ℂ (A.op ∘ t.rep)) ∧
    Nat.card A.R = Module.finrank ℂ (Submodule.span ℂ (Set.range A.op))

end Langlands.TraceFormula.Ordinary.WeightedCharacter.RGroup
