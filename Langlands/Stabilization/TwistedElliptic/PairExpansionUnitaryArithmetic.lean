import Langlands.GroupScheme.Examples.SU3RootParametersQuadratic
import Langlands.GroupScheme.Examples.HermitianMatrixBasic
import Langlands.Stabilization.TwistedElliptic.InnerForm

/-! # Quadratic and cyclotomic data for the degree-four unitary test -/

noncomputable section
open CategoryTheory AlgebraicGeometry Matrix

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GroupScheme.SU3Root GroupScheme.HermitianMatrix

/-- A quadratic coefficient field, two Hermitian forms, a Galois involution
and a fourth root of minus one with the required norm relation. -/
def PairExpansionUnitaryArithmeticStatement : Prop :=
  let K := AlgebraicClosure ℚ
  let P : Matrix (Fin 4) (Fin 4) K := diagonal ![1, 1, 1, -1]
  let J : Matrix (Fin 4) (Fin 4) K :=
    !![0, 0, 0, 1; 0, 0, -1, 0; 0, 1, 0, 0; -1, 0, 0, 0]
  ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ E) (_ : Algebra.IsQuadraticExtension ℚ E)
    (_ : Algebra.IsSeparable ℚ E) (j : E →ₐ[ℚ] K)
    (H H' : Form (fieldInvolution ℚ E) (Fin 4)) (i : K) (σ : Gal ℚ) (a : K)
    (ε : Gal ℚ → Prop),
    ((H.gram⁻¹ : GeneralLinearGroup (Fin 4) E) : Matrix (Fin 4) (Fin 4) E).map j = P ∧
    ((H'.gram⁻¹ : GeneralLinearGroup (Fin 4) E) : Matrix (Fin 4) (Fin 4) E).map j = i • J ∧
    i ^ 2 = -1 ∧ σ * σ = 1 ∧ a ^ 4 = -1 ∧ σ a * a = 1 ∧ IsLocallyConstant ε ∧ ε σ ∧
    ∀ τ : Gal ℚ, (¬ ε τ → ∀ x, τ (j x) = j x) ∧
      (ε τ → ∀ x, τ (j x) = j (conjugation ℚ E x))

end Langlands.Stabilization.TwistedElliptic
