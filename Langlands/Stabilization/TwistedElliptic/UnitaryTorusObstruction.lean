import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Complex.Basic

/-! # A matrix obstruction to identifying a toral representative -/

open Matrix

namespace Langlands.Stabilization.TwistedElliptic

/-- The transported norm cannot be self-adjoint for the skew form if the
transported Hermitian form has the indicated orthogonal block of degree four. -/
def UnitaryTorusObstructionStatement : Prop :=
  let ι := Fin 4 ⊕ Fin 2
  let D : Matrix ι ι ℂ := fromBlocks (-1) 0 0 1
  ∀ H K Y W N : Matrix ι ι ℂ,
    Hᴴ = H → H.det = -1 → Kᵀ = -K → K * K = -1 → Hᵀ * K * H = Kᴴ →
    W * Y = 1 → Y * W = 1 → D * Y = Y * N → N * K = K * Nᵀ →
    ∀ (b : ℂ) (V : Matrix (Fin 4) (Fin 4) ℂ) (T : Matrix (Fin 2) (Fin 2) ℂ),
      V * Vᵀ = 1 → V.det = -1 → Y * H * Yᴴ ≠ fromBlocks (b • V) 0 0 T

end Langlands.Stabilization.TwistedElliptic
