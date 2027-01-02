import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # Graph closure on orthogonal level blocks -/

noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

namespace Langlands.TraceFormula.TwistedDiscrete

/-- Graph closure from the algebraic direct sum. There is no action assigned
on the orthogonal complement of the closed span. -/
def closedBlockGraph {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : J → Submodule ℂ H) (A : ∀ j, B j →L[ℂ] B j) : Submodule ℂ (H × H) :=
  (Submodule.span ℂ {p : H × H | ∃ j, ∃ y : B j, p = ((y : H), (A j y : H))}).topologicalClosure

/-- The diagonal power on a single block, before taking the graph closure. -/
def blockPower {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (B : J → Submodule ℂ H) (μ : J → ℝ) (n : ℕ) (j : J) : B j →L[ℂ] B j :=
  ((μ j : ℂ) ^ n) • ContinuousLinearMap.id ℂ (B j)

/-- Closed block action by projection equations, with the elliptic cancellation
rule for a bounded regularized operator. -/
def OrthogonalBlockGraphStatement : Prop :=
  ∀ {J H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (B : J → Submodule ℂ H) [∀ j, FiniteDimensional ℂ (B j)],
    (Pairwise fun i j => B i ⟂ B j) →
    ∀ A : ∀ j, B j →L[ℂ] B j,
    let L := (⨆ j, B j).topologicalClosure
    (∀ y z : H, (y, z) ∈ closedBlockGraph B A ↔
      y ∈ L ∧ z ∈ L ∧ ∀ j, (B j).orthogonalProjectionOnto z =
        A j ((B j).orthogonalProjectionOnto y)) ∧
    (∀ y z z' : H, (y, z) ∈ closedBlockGraph B A → (y, z') ∈ closedBlockGraph B A → z = z') ∧
    ∀ (μ : J → ℝ) (k : ℕ) (T : H →L[ℂ] H), (∀ j, 1 ≤ μ j) →
      (∀ j, ∀ v : B j, T (v : H) = ((((μ j ^ 2) ^ k)⁻¹ : ℝ) : ℂ) • (A j v : H)) →
      ∀ y z : H, (y, z) ∈ closedBlockGraph B (blockPower B μ (2 * k)) →
        (y, T z) ∈ closedBlockGraph B A


end Langlands.TraceFormula.TwistedDiscrete
