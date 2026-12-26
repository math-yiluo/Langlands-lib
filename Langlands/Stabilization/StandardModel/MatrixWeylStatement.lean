import Langlands.Stabilization.StandardModel.MatrixSchemeStatement
import Langlands.Stabilization.StandardModel.MatrixRootSchemeStatement
import Langlands.LinearAlgebra.DominantTriangularInvariants
import Mathlib.LinearAlgebra.RootSystem.Reduced

/-! # The matrix normalizer quotient on the chart lattice -/

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Coefficient Langlands.LinearAlgebra.DominantTriangular

/-- The normalizer acts by the full reflection group of the actual adjoint roots
on the integral character lattice, with kernel the given maximal torus. -/
def MatrixWeylStatement : Prop :=
  MatrixSchemeStatement → MatrixRootSchemeStatement →
  ∀ {n : ℕ} (H : Subgroup (ComplexGL n)), Reductive H → neutral H = H →
    ∀ B : BasedTorus H,
      let X := Fin B.chart.rank → ℤ
      let N := H ⊓ Subgroup.normalizer (B.T : Set _)
      ∃ (J : Type) (_ : Finite J) (P : RootDatum J X X) (b : P.Base)
        (a : N →* (X ≃ₗ[ℤ] X)),
        P.IsReduced ∧ (∀ x y, P.toLinearMap x y = ∑ k, x k * y k) ∧
        (∀ α, α ∈ Set.range P.root ↔ IsRoot H B.chart α) ∧
        (∀ j, b.IsPos j ↔ P.root j ∈ B.positive) ∧
        (∀ (g : N) α z z', g.val * (B.chart.coord z').val = (B.chart.coord z).val * g.val →
          torusCharacter (a g α) z = torusCharacter α z') ∧
        a.ker = B.T.subgroupOf N ∧ a.range = reflectionGroup P

end Langlands.Stabilization.StandardModel
