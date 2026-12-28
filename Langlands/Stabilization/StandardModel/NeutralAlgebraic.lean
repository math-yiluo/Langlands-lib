import Langlands.Stabilization.StandardModel.EigenvalueGroup
import Langlands.Stabilization.StandardModel.CompatibleLogarithms
import Langlands.Stabilization.StandardModel.NeutralBaire

/-! # Algebraicity of the topological identity component -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter Coefficient EigenvalueGroup

/-- The identity component for the usual complex topology is Zariski closed. -/
theorem Algebraic.neutral {n : ℕ} {G : Subgroup (ComplexGL n)} (ha : Algebraic G) :
    Algebraic (neutral G) := by
  apply NeutralBaire.algebraic ha (equation n) (nonzero n)
  intro x hx ht
  obtain ⟨L⟩ := ExponentialPolynomials.logarithms (fg x) (free x ht)
  exact MatrixInterpolation.mem_neutral L ha hx (covered x) (covered_inv x)

end Langlands.Stabilization.StandardModel
